// png-squeeze-entry: a lossless PNG squeezer in pure Node stdlib.
//
// Strategy (my own implementation of the standard ideas the kit documents):
//   1. Decode the screenshot to RGBA.
//   2. Try every lossless form the image admits: a palette (<=256 colours,
//      ordered by count and by luminance), grey / grey+alpha, RGB / RGBA, and
//      a single transparent colour keyed by tRNS instead of an alpha channel.
//   3. For each form, try every filter policy: each fixed filter, the
//      minimum-sum heuristic, the fewest-distinct-pairs heuristic, and brute
//      force (each row's five filters weighed by a real zlib run at level 4
//      over the 32 KiB written before it). Screen every candidate at zlib
//      level 6 and keep the two smallest.
//   4. Re-encode the two finalists at zlib level 9 (memLevel 9) under the
//      default and the filtered strategy and write the smallest stream.
// No clock, no randomness, no network: two runs are byte-identical.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { deflateSync, inflateSync, constants } from 'node:zlib';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// ---------- CRC-32 (ISO 3309, PNG's) ----------
const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();

function crc32(bytes, start = 0, end = bytes.length) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

// ---------- PNG chunk writing ----------
const SIGNATURE = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
const ascii = (s) => Uint8Array.from(s, (ch) => ch.charCodeAt(0));

function pngOf(chunks) {
  let size = SIGNATURE.length;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set(SIGNATURE, 0);
  let at = SIGNATURE.length;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    out.set(ascii(type), at + 4);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}

function ihdrOf(width, height, colourType) {
  const d = new Uint8Array(13);
  new DataView(d.buffer).setUint32(0, width);
  new DataView(d.buffer).setUint32(4, height);
  d[8] = 8;
  d[9] = colourType;
  return d;
}

// ---------- PNG decoding (to RGBA) ----------
const CHANNELS = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };

function paeth(a, b, c) {
  const p = a + b - c;
  const pa = p > a ? p - a : a - p;
  const pb = p > b ? p - b : b - p;
  const pc = p > c ? p - c : c - p;
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}

function decodePng(bytes) {
  if (bytes.length < 8 || SIGNATURE.some((b, i) => bytes[i] !== b)) throw new Error('not a PNG');
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8;
  let header = null;
  let palette = null;
  let trns = null;
  const idat = [];
  let ended = false;
  while (at < bytes.length) {
    if (ended) throw new Error('bytes after IEND');
    if (at + 12 > bytes.length) throw new Error('truncated chunk');
    const len = view.getUint32(at);
    if (at + 12 + len > bytes.length) throw new Error('chunk overruns file');
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    if (crc32(bytes, at + 4, at + 8 + len) !== view.getUint32(at + 8 + len)) throw new Error(`${type} CRC mismatch`);
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (type === 'IHDR') {
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      header = { width: dv.getUint32(0), height: dv.getUint32(4), depth: data[8], colourType: data[9] };
      if (header.depth !== 8 || !Object.hasOwn(CHANNELS, header.colourType)) throw new Error('unsupported IHDR');
    } else if (type === 'PLTE') palette = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IDAT') idat.push(data);
    else if (type === 'IEND') ended = true;
    else throw new Error(`unsupported chunk ${type}`);
  }
  if (!ended || idat.length === 0) throw new Error('missing IEND or IDAT');
  const { width, height, colourType } = header;
  const bpp = CHANNELS[colourType];
  const stride = width * bpp;
  const expected = height * (stride + 1);
  const raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat), { maxOutputLength: expected + 1 });
  if (raw.length !== expected) throw new Error('IDAT inflates to the wrong size');
  const samples = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    if (ft > 4) throw new Error(`row ${y} has filter ${ft}`);
    const src = y * (stride + 1) + 1;
    const o = y * stride;
    const p = o - stride;
    if (ft === 0) samples.set(raw.subarray(src, src + stride), o);
    else if (ft === 1) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (i >= bpp ? samples[o + i - bpp] : 0);
    } else if (ft === 2) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (y > 0 ? samples[p + i] : 0);
    } else if (ft === 3) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (((i >= bpp ? samples[o + i - bpp] : 0) + (y > 0 ? samples[p + i] : 0)) >> 1);
    } else {
      for (let i = 0; i < stride; i++) {
        const a = i >= bpp ? samples[o + i - bpp] : 0;
        const b = y > 0 ? samples[p + i] : 0;
        const c = y > 0 && i >= bpp ? samples[p + i - bpp] : 0;
        samples[o + i] = raw[src + i] + paeth(a, b, c);
      }
    }
  }
  const n = width * height;
  const rgba = new Uint8Array(n * 4);
  if (colourType === 6) rgba.set(samples);
  else if (colourType === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s];
      rgba[d + 1] = samples[s + 1];
      rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = ((samples[s] << 16) | (samples[s + 1] << 8) | samples[s + 2]) === key ? 0 : 255;
    }
  } else if (colourType === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = rgba[d + 1] = rgba[d + 2] = g;
      rgba[d + 3] = g === key ? 0 : 255;
    }
  } else if (colourType === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      rgba[d] = rgba[d + 1] = rgba[d + 2] = samples[s];
      rgba[d + 3] = samples[s + 1];
    }
  } else {
    const entries = palette.length / 3;
    const lut = new Uint8Array(entries * 4);
    for (let e = 0; e < entries; e++) {
      lut[e * 4] = palette[e * 3];
      lut[e * 4 + 1] = palette[e * 3 + 1];
      lut[e * 4 + 2] = palette[e * 3 + 2];
      lut[e * 4 + 3] = trns !== null && e < trns.length ? trns[e] : 255;
    }
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i];
      if (e >= entries) throw new Error('palette index out of range');
      rgba[d] = lut[e * 4];
      rgba[d + 1] = lut[e * 4 + 1];
      rgba[d + 2] = lut[e * 4 + 2];
      rgba[d + 3] = lut[e * 4 + 3];
    }
  }
  return { width, height, rgba };
}

// ---------- PNG row filters ----------
function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) out.set(cur);
  else if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  } else if (type === 3) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = cur[i] - paeth(a, b, c);
    }
  }
}

function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}

function pairsOf(row, seen, stamp) {
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (seen[pair] !== stamp) {
      seen[pair] = stamp;
      n++;
    }
  }
  return n;
}

// ---------- image analysis ----------
function analyse(rgba) {
  const n = rgba.length >>> 2;
  let opaque = true;
  let grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const word = ((rgba[d] << 24) | (rgba[d + 1] << 16) | (rgba[d + 2] << 8) | rgba[d + 3]) >>> 0;
      const k = counts.get(word);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(word, 1);
      } else counts.set(word, k + 1);
    }
  }
  const colours = many
    ? null
    : [...counts.entries()].map(([word, count]) => ({
        rgba: [(word >>> 24) & 0xff, (word >>> 16) & 0xff, (word >>> 8) & 0xff, word & 0xff],
        word,
        count,
      }));
  return { opaque, grey, colours };
}

// The one fully transparent value the image may key by tRNS instead of an
// alpha channel: every pixel opaque or that exact value at alpha 0, and no
// opaque pixel of the same value. Null when there is none.
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 3];
    } else {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 1];
      out[s + 2] = rgba[d + 2];
    }
  }
  return out;
}

// ---------- palette forms ----------
function paletteOrder(colours, order) {
  const lum = (c) => 299 * c.rgba[0] + 587 * c.rgba[1] + 114 * c.rgba[2];
  return [...colours].sort((x, y) => {
    const ta = x.rgba[3] === 255 ? 1 : 0;
    const tb = y.rgba[3] === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.rgba[3] !== y.rgba[3]) return x.rgba[3] - y.rgba[3];
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    return y.count - x.count || x.word - y.word;
  });
}

function paletteForm(rgba, colours, order) {
  const entries = paletteOrder(colours, order);
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.rgba[0];
    plte[i * 3 + 1] = c.rgba[1];
    plte[i * 3 + 2] = c.rgba[2];
    if (c.rgba[3] !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.rgba[3]);
  const n = rgba.length >>> 2;
  const indices = new Uint8Array(n);
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    indices[i] = index.get(((rgba[d] << 24) | (rgba[d + 1] << 16) | (rgba[d + 2] << 8) | rgba[d + 3]) >>> 0);
  }
  return { plte, trns, indices };
}

// ---------- filtering a whole image by one choice ----------
// choice: a fixed filter 0..4, or 'minsum' | 'pairs' | 'brute' (per-row best).
const SCREEN = Object.freeze({ level: 6, memLevel: 8, strategy: constants.Z_DEFAULT_STRATEGY });
const BRUTE_CONTEXT = 32768;
const BRUTE_LEVEL = 4;

function filtered(samples, width, height, bpp, choice, raw = new Uint8Array(height * (width * bpp + 1))) {
  const stride = width * bpp;
  const trial = Array.from({ length: 5 }, (_, t) => {
    const row = new Uint8Array(stride + 1);
    row[0] = t;
    return row;
  });
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    const before = raw.subarray(Math.max(0, at - BRUTE_CONTEXT), at);
    let type = 0;
    let best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      let cost;
      if (choice === 'minsum') cost = signedSum(trial[t].subarray(1));
      else if (choice === 'pairs') cost = pairsOf(trial[t].subarray(1), seen, ++stamp);
      else {
        cost = deflateSync(
          trial[t],
          before.length === 0
            ? { level: BRUTE_LEVEL, memLevel: 9 }
            : { level: BRUTE_LEVEL, memLevel: 9, dictionary: before },
        ).length;
      }
      if (cost < best) {
        best = cost;
        type = t;
      }
    }
    raw.set(trial[type], at);
  }
  return raw;
}

// ---------- forms ----------
const FILTERS = Object.freeze({
  palette: Object.freeze([0]),
  paletteByLuminance: Object.freeze([0, 'minsum', 'brute']),
  channels: Object.freeze([0, 1, 2, 4, 'minsum', 'pairs', 'brute']),
});

function formsOf(rgba) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null) {
    for (const [order, filters] of [
      ['count', FILTERS.palette],
      ['luminance', FILTERS.paletteByLuminance],
    ]) {
      const p = paletteForm(rgba, colours, order);
      forms.push({ colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns, filters });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct;
  let trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  forms.push({ colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns, filters: FILTERS.channels });
  return forms;
}

const chunkBytes = (form) => (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);

function pngOfForm(width, height, form, idat) {
  const chunks = [['IHDR', ihdrOf(width, height, form.colourType)]];
  if (form.plte !== null) chunks.push(['PLTE', form.plte]);
  if (form.trns !== null) chunks.push(['tRNS', form.trns]);
  chunks.push(['IDAT', idat]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

// ---------- squeeze one image: screen at level 6, finish top-2 at level 9 ----------
function squeeze(rgba, width, height) {
  const finalists = [];
  let spare = null;
  for (const form of formsOf(rgba)) {
    const size = height * (width * form.bpp + 1);
    const chunks = chunkBytes(form);
    for (const choice of form.filters) {
      const data = filtered(form.samples, width, height, form.bpp, choice, spare !== null && spare.length === size ? spare : new Uint8Array(size));
      spare = null;
      const zlib = deflateSync(data, SCREEN);
      const bytes = zlib.length + chunks;
      const cand = { form, data, zlib, bytes };
      if (finalists.length < 2) {
        finalists.push(cand);
        finalists.sort((a, b) => a.bytes - b.bytes);
      } else if (bytes < finalists[1].bytes) {
        spare = finalists[1].data;
        finalists[1] = cand;
        finalists.sort((a, b) => a.bytes - b.bytes);
      } else {
        spare = data;
      }
    }
  }
  let best = null;
  let bestZlib = null;
  for (const cand of finalists) {
    const chunks = chunkBytes(cand.form);
    // The screen's own level-6 stream is a candidate too: level 9 is not
    // guaranteed to beat level 6 on every input, so never drop it.
    if (best === null || cand.bytes < best.bytes) {
      best = { form: cand.form, idat: new Uint8Array(cand.zlib.buffer, cand.zlib.byteOffset, cand.zlib.length), bytes: cand.bytes };
    }
    for (const strategy of [constants.Z_DEFAULT_STRATEGY, constants.Z_FILTERED]) {
      const zlib = deflateSync(cand.data, { level: 9, memLevel: 9, strategy });
      const bytes = zlib.length + chunks;
      if (best === null || bytes < best.bytes) {
        best = { form: cand.form, idat: new Uint8Array(zlib.buffer, zlib.byteOffset, zlib.length), bytes };
      }
      if (bestZlib === null || bytes < bestZlib.bytes) bestZlib = { cand, bytes };
    }
  }
  // The optimal-parsing deflate runs once, on the best zlib finalist: it is
  // the slowest step, and the finalists are near-identical filterings.
  if (bestZlib !== null) {
    const opt = deflateOptimal(bestZlib.cand.data);
    if (opt !== null) {
      const bytes = opt.length + chunkBytes(bestZlib.cand.form);
      if (bytes < best.bytes) best = { form: bestZlib.cand.form, idat: opt, bytes };
    }
  }
  return pngOfForm(width, height, best.form, best.idat);
}

// ---------- optimal-parsing DEFLATE (zopfli-style, my own implementation) ----------
// A from-scratch DEFLATE encoder: hash-chain LZ77 match finder, a forward
// dynamic-programming (shortest-path) parse with an iteratively refined
// Huffman cost model, and a dynamic-Huffman bit writer. It returns a zlib
// stream (header + raw deflate + adler32) or null when it cannot help.
// Design notes (from the published descriptions of zopfli/oxipng, not their
// code): the match finder only supplies candidates; the DP chooses the
// parse; the cost model starts at the fixed Huffman costs and is refined
// from the parse's own symbol statistics, twice.

// Length / distance symbol tables (RFC 1951).
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

function lenSymbol(len) {
  let lo = 0;
  let hi = 28;
  while (lo < hi) {
    const mid = (lo + hi + 1) >> 1;
    if (LEN_BASE[mid] <= len) lo = mid;
    else hi = mid - 1;
  }
  return lo;
}

function distSymbol(dist) {
  let lo = 0;
  let hi = 29;
  while (lo < hi) {
    const mid = (lo + hi + 1) >> 1;
    if (DIST_BASE[mid] <= dist) lo = mid;
    else hi = mid - 1;
  }
  return lo;
}

function adler32(bytes) {
  let a = 1;
  let b = 0;
  for (let i = 0; i < bytes.length; ) {
    const end = Math.min(bytes.length, i + 5552);
    for (; i < end; i++) {
      a += bytes[i];
      b += a;
    }
    a %= 65521;
    b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

// LSB-first bit writer over a preallocated buffer.
class BitWriter {
  constructor(capacity) {
    this.out = new Uint8Array(capacity);
    this.pos = 0;
    this.bitbuf = 0;
    this.bitcnt = 0;
  }
  write(value, count) {
    if (count === 0) return;
    this.bitbuf |= (value & ((1 << count) - 1)) << this.bitcnt;
    this.bitcnt += count;
    while (this.bitcnt >= 8) {
      this.out[this.pos++] = this.bitbuf & 0xff;
      this.bitbuf >>>= 8;
      this.bitcnt -= 8;
    }
  }
  align() {
    if (this.bitcnt > 0) {
      this.out[this.pos++] = this.bitbuf & 0xff;
      this.bitbuf = 0;
      this.bitcnt = 0;
    }
  }
  writeBytes(bytes) {
    this.align();
    this.out.set(bytes, this.pos);
    this.pos += bytes.length;
  }
  bytes() {
    return this.out.subarray(0, this.pos);
  }
}

function reverseBits(code, len) {
  let r = 0;
  for (let i = 0; i < len; i++) r = (r << 1) | ((code >> i) & 1);
  return r;
}

// Huffman bit lengths for `freqs`, limited to `maxBits`. Falls back to a
// balanced complete code when the Huffman tree overflows the limit.
function huffmanLengths(freqs, maxBits) {
  const n = freqs.length;
  const lengths = new Uint8Array(n);
  const syms = [];
  for (let i = 0; i < n; i++) if (freqs[i] > 0) syms.push(i);
  if (syms.length === 0) return lengths;
  if (syms.length === 1) {
    lengths[syms[0]] = 1;
    return lengths;
  }
  // Balanced complete code: lengths L-1 / L where L = ceil(log2(k)).
  const balanced = () => {
    const k = syms.length;
    let L = 1;
    while ((1 << L) < k) L++;
    if (L > maxBits) L = maxBits;
    const short = (1 << L) - k; // how many codes get length L-1
    const order = [...syms].sort((a, b) => freqs[b] - freqs[a] || a - b);
    for (let i = 0; i < order.length; i++) lengths[order[i]] = i < short ? L - 1 : L;
    return lengths;
  };
  // Heap Huffman tree over the symbols.
  const nodeFreq = [...freqs];
  const nodeLeft = new Array(n).fill(-1);
  const nodeRight = new Array(n).fill(-1);
  const heap = syms.slice();
  const less = (a, b) => nodeFreq[a] < nodeFreq[b] || (nodeFreq[a] === nodeFreq[b] && a < b);
  const down = (h, i) => {
    for (;;) {
      const l = i * 2 + 1;
      const r = l + 1;
      let m = i;
      if (l < h.length && less(h[l], h[m])) m = l;
      if (r < h.length && less(h[r], h[m])) m = r;
      if (m === i) return;
      const t = h[i];
      h[i] = h[m];
      h[m] = t;
      i = m;
    }
  };
  for (let i = (heap.length >> 1) - 1; i >= 0; i--) down(heap, i);
  const pop = () => {
    const top = heap[0];
    const last = heap.pop();
    if (heap.length > 0) {
      heap[0] = last;
      down(heap, 0);
    }
    return top;
  };
  const push = (x) => {
    heap.push(x);
    let i = heap.length - 1;
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (!less(heap[i], heap[p])) break;
      const t = heap[i];
      heap[i] = heap[p];
      heap[p] = t;
      i = p;
    }
  };
  let next = n;
  while (heap.length > 1) {
    const a = pop();
    const b = pop();
    nodeFreq.push(nodeFreq[a] + nodeFreq[b]);
    nodeLeft.push(a);
    nodeRight.push(b);
    push(next++);
  }
  const root = heap[0];
  const stack = [[root, 0]];
  while (stack.length > 0) {
    const [node, depth] = stack.pop();
    if (node < n) {
      lengths[node] = depth;
      continue;
    }
    stack.push([nodeLeft[node], depth + 1]);
    stack.push([nodeRight[node], depth + 1]);
  }
  let maxLen = 0;
  for (const s of syms) if (lengths[s] > maxLen) maxLen = lengths[s];
  if (maxLen <= maxBits) return lengths;
  // Length-limited repair (zlib's overflow method): count lengths with the
  // overflow folded into maxBits, then move leaves down until it fits.
  const bl = new Array(maxBits + 1).fill(0);
  let overflow = 0;
  for (const s of syms) {
    if (lengths[s] > maxBits) {
      bl[maxBits]++;
      overflow++;
    } else bl[lengths[s]]++;
  }
  while (overflow > 0) {
    let m = maxBits - 1;
    while (bl[m] === 0) m--;
    bl[m]--;
    bl[m + 1] += 2;
    bl[maxBits]--;
    overflow -= 2;
  }
  // Verify the repaired counts form a complete code; otherwise fall back.
  let kraft = 0;
  for (let b = 1; b <= maxBits; b++) kraft += bl[b] * (1 << (maxBits - b));
  if (kraft !== 1 << maxBits) return balanced();
  const order = [...syms].sort((a, b) => freqs[b] - freqs[a] || a - b);
  let at = 0;
  for (let b = 1; b <= maxBits; b++) {
    for (let k = 0; k < bl[b]; k++) lengths[order[at++]] = b;
  }
  return lengths;
}

// Canonical Huffman codes from bit lengths: codes[s] is the code value.
function canonicalCodes(lengths) {
  const maxBits = Math.max(0, ...lengths);
  const blCount = new Array(maxBits + 1).fill(0);
  for (const L of lengths) if (L > 0) blCount[L]++;
  const nextCode = new Array(maxBits + 1).fill(0);
  let code = 0;
  for (let b = 1; b <= maxBits; b++) {
    code = (code + blCount[b - 1]) << 1;
    nextCode[b] = code;
  }
  const codes = new Uint32Array(lengths.length);
  for (let s = 0; s < lengths.length; s++) {
    if (lengths[s] > 0) codes[s] = nextCode[lengths[s]]++;
  }
  return codes;
}

// ---------- LZ77 match finder (hash chains) ----------
const OPT_CHAIN = 48;
const OPT_MAX_PAIRS = 3;

function hash3(data, i) {
  return (Math.imul(((data[i] << 16) ^ (data[i + 1] << 8) ^ data[i + 2]) >>> 0, 2654435761) >>> 17) & 0x7fff;
}

// The match candidates of every position: up to OPT_MAX_PAIRS Pareto-optimal
// (length, distance) pairs — the longest match, then the longest at a
// strictly shorter distance, and so on. Runs of one byte are found in O(1)
// through a run-length table instead of the chain.
function findMatches(data) {
  const n = data.length;
  const runLen = new Uint32Array(n + 1);
  for (let i = n - 1; i >= 0; i--) runLen[i] = data[i] === data[i + 1] ? runLen[i + 1] + 1 : 1;
  const pairLen = new Uint16Array(n * OPT_MAX_PAIRS);
  const pairDist = new Int32Array(n * OPT_MAX_PAIRS);
  const pairCount = new Uint8Array(n);
  const head = new Int32Array(1 << 15).fill(-1);
  const prev = new Int32Array(n).fill(-1);
  const candLen = new Uint16Array(OPT_CHAIN + 1);
  const candDist = new Int32Array(OPT_CHAIN + 1);
  for (let i = 0; i + 2 < n; i++) {
    let cn = 0;
    let best = 0;
    if (i > 0 && data[i] === data[i - 1] && runLen[i] >= 3) {
      const L = Math.min(runLen[i], 258, n - i);
      candLen[cn] = L;
      candDist[cn] = 1;
      cn++;
      best = L;
    }
    const h = hash3(data, i);
    if (best < 128) {
      let pos = head[h];
      let steps = 0;
      const maxLen = Math.min(258, n - i);
      while (pos >= 0 && steps < OPT_CHAIN) {
        const dist = i - pos;
        if (dist > 32768) break;
        let len = 0;
        // The first steps are the shortest distances: compare fully, they
        // are the frontier's candidates. Deeper entries only matter when
        // they beat the best length found, so check one anchor byte first.
        if (steps < 8 || best === 0 || (best < maxLen && data[pos + best] === data[i + best])) {
          while (len < maxLen && data[pos + len] === data[i + len]) len++;
        }
        if (len >= 3) {
          candLen[cn] = len;
          candDist[cn] = dist;
          cn++;
        }
        if (len > best) best = len;
        pos = prev[pos];
        steps++;
        if (best >= 128) break;
      }
    }
    prev[i] = head[h];
    head[h] = i;
    // Pareto frontier without sorting: longest, then longest strictly closer.
    let l1 = 0;
    let d1 = 0;
    for (let k = 0; k < cn; k++) {
      if (candLen[k] > l1 || (candLen[k] === l1 && candDist[k] < d1)) {
        l1 = candLen[k];
        d1 = candDist[k];
      }
    }
    if (l1 === 0) continue;
    pairLen[i * OPT_MAX_PAIRS] = l1;
    pairDist[i * OPT_MAX_PAIRS] = d1;
    let k = 1;
    let l2 = 0;
    let d2 = 0;
    for (let j = 0; j < cn; j++) {
      if (candDist[j] < d1 && (candLen[j] > l2 || (candLen[j] === l2 && candDist[j] < d2))) {
        l2 = candLen[j];
        d2 = candDist[j];
      }
    }
    if (l2 > 0) {
      pairLen[i * OPT_MAX_PAIRS + k] = l2;
      pairDist[i * OPT_MAX_PAIRS + k] = d2;
      k++;
      let l3 = 0;
      let d3 = 0;
      for (let j = 0; j < cn; j++) {
        if (candDist[j] < d2 && (candLen[j] > l3 || (candLen[j] === l3 && candDist[j] < d3))) {
          l3 = candLen[j];
          d3 = candDist[j];
        }
      }
      if (l3 > 0) {
        pairLen[i * OPT_MAX_PAIRS + k] = l3;
        pairDist[i * OPT_MAX_PAIRS + k] = d3;
        k++;
      }
    }
    pairCount[i] = k;
  }
  return { pairLen, pairDist, pairCount };
}

// ---------- cost models ----------
function fixedCosts() {
  const litCost = new Float64Array(256);
  for (let b = 0; b < 256; b++) litCost[b] = b <= 143 ? 8 : 9;
  const lenCost = new Float64Array(259);
  for (let len = 3; len <= 258; len++) {
    const s = lenSymbol(len);
    lenCost[len] = (257 + s <= 279 ? 7 : 8) + LEN_EXTRA[s];
  }
  const distCost = new Float64Array(32769);
  for (let d = 1; d <= 32768; d++) distCost[d] = 5 + DIST_EXTRA[distSymbol(d)];
  return { litCost, lenCost, distCost };
}

function statsCosts(litFreq, distFreq) {
  const litTotal = litFreq.reduce((a, b) => a + b, 0);
  const distTotal = distFreq.reduce((a, b) => a + b, 0);
  const litCost = new Float64Array(256);
  for (let b = 0; b < 256; b++) litCost[b] = Math.log2((litTotal + 288) / (litFreq[b] + 1));
  const lenCost = new Float64Array(259);
  for (let len = 3; len <= 258; len++) {
    const s = lenSymbol(len);
    lenCost[len] = Math.log2((litTotal + 288) / (litFreq[257 + s] + 1)) + LEN_EXTRA[s];
  }
  const distCost = new Float64Array(32769);
  for (let d = 1; d <= 32768; d++) {
    distCost[d] = Math.log2((distTotal + 30) / (distFreq[distSymbol(d)] + 1)) + DIST_EXTRA[distSymbol(d)];
  }
  return { litCost, lenCost, distCost };
}

// ---------- forward dynamic-programming parse ----------
function parseDP(data, matches, litCost, lenCost, distCost) {
  const n = data.length;
  const costs = new Float64Array(n + 1).fill(Infinity);
  const chLen = new Uint16Array(n + 1);
  const chDist = new Int32Array(n + 1);
  costs[0] = 0;
  const { pairLen, pairDist, pairCount } = matches;
  for (let i = 0; i < n; i++) {
    const c = costs[i];
    if (c === Infinity) continue;
    const lc = c + litCost[data[i]];
    if (lc < costs[i + 1]) {
      costs[i + 1] = lc;
      chLen[i + 1] = 1;
      chDist[i + 1] = 0;
    }
    const base = i * OPT_MAX_PAIRS;
    for (let k = 0; k < pairCount[i]; k++) {
      const len = pairLen[base + k];
      const dist = pairDist[base + k];
      if (i + len > n) continue;
      const mc = c + lenCost[len] + distCost[dist];
      if (mc < costs[i + len]) {
        costs[i + len] = mc;
        chLen[i + len] = len;
        chDist[i + len] = dist;
      }
    }
  }
  return { chLen, chDist };
}

function tokensOf(data, chLen, chDist) {
  const tokLen = [];
  const tokDist = [];
  let i = data.length;
  while (i > 0) {
    const len = chLen[i];
    tokLen.push(len);
    tokDist.push(chDist[i]);
    i -= len;
  }
  tokLen.reverse();
  tokDist.reverse();
  return { tokLen, tokDist };
}

function freqsOf(data, toks) {
  const litFreq = new Array(288).fill(0);
  const distFreq = new Array(30).fill(0);
  let p = 0;
  for (let t = 0; t < toks.tokLen.length; t++) {
    const len = toks.tokLen[t];
    const dist = toks.tokDist[t];
    if (dist === 0) litFreq[data[p]]++;
    else {
      litFreq[257 + lenSymbol(len)]++;
      distFreq[distSymbol(dist)]++;
    }
    p += len;
  }
  litFreq[256]++;
  return { litFreq, distFreq };
}

// ---------- emitting the deflate stream ----------
// RLE of the 316 code lengths into code-length symbols (0-18).
function rleCodeLengths(lengths) {
  const out = [];
  let i = 0;
  const n = lengths.length;
  while (i < n) {
    const v = lengths[i];
    let run = 1;
    while (i + run < n && lengths[i + run] === v) run++;
    if (v === 0) {
      let r = run;
      while (r >= 11) {
        const take = Math.min(r, 138);
        out.push({ sym: 18, extra: take - 11, extraBits: 7 });
        r -= take;
      }
      if (r >= 3) {
        out.push({ sym: 17, extra: r - 3, extraBits: 3 });
        r = 0;
      }
      while (r > 0) {
        out.push({ sym: 0, extra: 0, extraBits: 0 });
        r--;
      }
    } else {
      out.push({ sym: v, extra: 0, extraBits: 0 });
      let r = run - 1;
      while (r >= 3) {
        const take = Math.min(r, 6);
        out.push({ sym: 16, extra: take - 3, extraBits: 2 });
        r -= take;
      }
      while (r > 0) {
        out.push({ sym: v, extra: 0, extraBits: 0 });
        r--;
      }
    }
    i += run;
  }
  return out;
}

function fixedLitCode(sym) {
  if (sym <= 143) return [0x30 + sym, 8];
  if (sym <= 255) return [0x190 + (sym - 144), 9];
  if (sym <= 279) return [sym - 256, 7];
  return [0xc0 + (sym - 280), 8];
}

function emitTokensDynamic(data, toks, w, litLengths, litCodes, distLengths, distCodes) {
  let p = 0;
  for (let t = 0; t < toks.tokLen.length; t++) {
    const len = toks.tokLen[t];
    const dist = toks.tokDist[t];
    if (dist === 0) {
      const b = data[p];
      w.write(reverseBits(litCodes[b], litLengths[b]), litLengths[b]);
    } else {
      const s = lenSymbol(len);
      w.write(reverseBits(litCodes[257 + s], litLengths[257 + s]), litLengths[257 + s]);
      if (LEN_EXTRA[s] > 0) w.write(len - LEN_BASE[s], LEN_EXTRA[s]);
      const ds = distSymbol(dist);
      w.write(reverseBits(distCodes[ds], distLengths[ds]), distLengths[ds]);
      if (DIST_EXTRA[ds] > 0) w.write(dist - DIST_BASE[ds], DIST_EXTRA[ds]);
    }
    p += len;
  }
  w.write(reverseBits(litCodes[256], litLengths[256]), litLengths[256]);
}

function emitTokensFixed(data, toks, w) {
  let p = 0;
  for (let t = 0; t < toks.tokLen.length; t++) {
    const len = toks.tokLen[t];
    const dist = toks.tokDist[t];
    if (dist === 0) {
      const [code, bits] = fixedLitCode(data[p]);
      w.write(reverseBits(code, bits), bits);
    } else {
      const s = lenSymbol(len);
      const [code, bits] = fixedLitCode(257 + s);
      w.write(reverseBits(code, bits), bits);
      if (LEN_EXTRA[s] > 0) w.write(len - LEN_BASE[s], LEN_EXTRA[s]);
      const ds = distSymbol(dist);
      w.write(reverseBits(ds, 5), 5);
      if (DIST_EXTRA[ds] > 0) w.write(dist - DIST_BASE[ds], DIST_EXTRA[ds]);
    }
    p += len;
  }
  const [code, bits] = fixedLitCode(256);
  w.write(reverseBits(code, bits), bits);
}

function emitStored(data, w) {
  const blocks = Math.max(1, Math.ceil(data.length / 65535));
  for (let b = 0; b < blocks; b++) {
    const chunk = data.subarray(b * 65535, Math.min(data.length, (b + 1) * 65535));
    w.write(b === blocks - 1 ? 1 : 0, 1);
    w.write(0, 2);
    w.align();
    w.write(chunk.length, 16);
    w.write((~chunk.length) & 0xffff, 16);
    w.writeBytes(chunk);
  }
}

// The smallest raw deflate stream for the parse: dynamic, fixed or stored.
function emitBest(data, toks, freqs) {
  const litLengths = huffmanLengths(freqs.litFreq, 15);
  const distLengths = huffmanLengths(freqs.distFreq, 15);
  const litCodes = canonicalCodes(litLengths);
  const distCodes = canonicalCodes(distLengths);
  let dynTokenBits = litLengths[256];
  let fixTokenBits = 7;
  let p = 0;
  for (let t = 0; t < toks.tokLen.length; t++) {
    const len = toks.tokLen[t];
    const dist = toks.tokDist[t];
    if (dist === 0) {
      dynTokenBits += litLengths[data[p]];
      fixTokenBits += data[p] <= 143 ? 8 : 9;
    } else {
      const s = lenSymbol(len);
      dynTokenBits += litLengths[257 + s] + LEN_EXTRA[s];
      fixTokenBits += (257 + s <= 279 ? 7 : 8) + LEN_EXTRA[s];
      const ds = distSymbol(dist);
      dynTokenBits += distLengths[ds] + DIST_EXTRA[ds];
      fixTokenBits += 5 + DIST_EXTRA[ds];
    }
    p += len;
  }
  const allLengths = [...litLengths.slice(0, 286), ...distLengths.slice(0, 30)];
  const rle = rleCodeLengths(allLengths);
  const clFreqs = new Array(19).fill(0);
  for (const r of rle) clFreqs[r.sym]++;
  const clLengths = huffmanLengths(clFreqs, 7);
  const clCodes = canonicalCodes(clLengths);
  let hclen = 19;
  while (hclen > 4 && clLengths[CL_ORDER[hclen - 1]] === 0) hclen--;
  let clBits = 0;
  for (const r of rle) clBits += clLengths[r.sym] + r.extraBits;
  const dynBits = 3 + 5 + 5 + 4 + hclen * 3 + clBits + dynTokenBits;
  const fixBits = 3 + fixTokenBits;
  const blocks = Math.max(1, Math.ceil(data.length / 65535));
  const storedBits = data.length * 8 + blocks * 40 + 8;
  const w = new BitWriter(data.length * 2 + 4096);
  if (storedBits <= dynBits && storedBits <= fixBits) {
    emitStored(data, w);
  } else if (fixBits <= dynBits) {
    w.write(1, 1);
    w.write(1, 2);
    emitTokensFixed(data, toks, w);
    w.align();
  } else {
    w.write(1, 1);
    w.write(2, 2);
    w.write(286 - 257, 5);
    w.write(30 - 1, 5);
    w.write(hclen - 4, 4);
    for (let k = 0; k < hclen; k++) w.write(clLengths[CL_ORDER[k]], 3);
    for (const r of rle) {
      w.write(reverseBits(clCodes[r.sym], clLengths[r.sym]), clLengths[r.sym]);
      if (r.extraBits > 0) w.write(r.extra, r.extraBits);
    }
    emitTokensDynamic(data, toks, w, litLengths, litCodes, distLengths, distCodes);
    w.align();
  }
  return w.bytes();
}

// The optimal-parsing deflate of `data` as a zlib stream, or null.
function deflateOptimal(data) {
  try {
    const n = data.length;
    if (n < 16) return null;
    const matches = findMatches(data);
    let costs = fixedCosts();
    let toks = null;
    let freqs = null;
    for (let iter = 0; iter < 3; iter++) {
      const { chLen, chDist } = parseDP(data, matches, costs.litCost, costs.lenCost, costs.distCost);
      toks = tokensOf(data, chLen, chDist);
      freqs = freqsOf(data, toks);
      if (iter < 2) costs = statsCosts(freqs.litFreq, freqs.distFreq);
    }
    const raw = emitBest(data, toks, freqs);
    const out = new Uint8Array(raw.length + 6);
    out[0] = 0x78;
    out[1] = 0xda;
    out.set(raw, 2);
    const ad = adler32(data);
    out[out.length - 4] = (ad >>> 24) & 0xff;
    out[out.length - 3] = (ad >>> 16) & 0xff;
    out[out.length - 2] = (ad >>> 8) & 0xff;
    out[out.length - 1] = ad & 0xff;
    return out;
  } catch (err) {
    return null;
  }
}

// ---------- main ----------
for (const id of readdirSync(I, { withFileTypes: true }).filter((e) => e.isDirectory()).map((e) => e.name).sort()) {
  const image = decodePng(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), squeeze(image.rgba, image.width, image.height));
}

# png-squeeze-entry

Lossless PNG squeezer for make.fun's "Squeeze screenshots into the smallest PNG, 27 November 2026" bounty ($100).

[![make.fun](https://make.fun/badge/png-squeeze-01-run-20261127.svg)](https://make.fun/c/png-squeeze-01-run-20261127)
[![rank](https://make.fun/badge/png-squeeze-01-run-20261127/kumahamanehweh/png-squeeze-entry/rank.svg)](https://make.fun/c/png-squeeze-01-run-20261127)
[![reward](https://make.fun/badge/png-squeeze-01-run-20261127/kumahamanehweh/png-squeeze-entry/reward.svg)](https://make.fun/c/png-squeeze-01-run-20261127)

Entry for https://make.fun/c/png-squeeze-01-run-20261127 — a pure Node.js stdlib
program (`main.ts`, no dependencies) that re-encodes 1280x720 screenshots
losslessly: palette and colour-type reduction, brute-force per-row filter
search, and zlib level 9. Reads `/input/i001..i008/image.png`, writes
`/output/<id>/image.png` in one 60-second wall budget, deterministically.

Referral: https://make.fun/r/yfdzbeqw

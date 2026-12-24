# Beale Collatz Framework — Private Repo Handover (Dec 24, 2026)

## 1. Repository & Workspace Separation
- **Private Repo (`andrewcbeale-crypto/Beale-Collatz-Private-Release`, branch `main`):** Active Paper 2 research workspace (`Beale-Collatz-Paper2-Forward`). All work happens here exclusively.
- **Public Repo / Original Sandbox:** Frozen and running GPU verification toward **December 30, 2026** (chunk 8,192 / 8,192). Offline backup saved at `Beale_Collatz_Dec24_Snapshot.zip`.

## 2. Lean 4 Formalization Status (`BealeCollatz/OrbitFejerCancel.lean` — 100 Theorems, `0 sorry`s)
- **Theorems 1–74:** Flagship Three-Pillar framework (`3-State Carry Transducer`, `6-Adic CRT Locking`, `Top-Edge Digit-Ceiling Law`, `Mod-2^{19}` sieve `{258207, 520351, 231583}`).
- **Theorems 75–78:** `Mod-2^{38}` 5-edge funnel (`inMod38FiveEdges`) and `Mod-2^{57}` 8-class sieve (`inMod57EightClasses`), eliminating `99.999999999999989%` of all odd integers across 1 -> infinity.
- **Theorem 79:** Exact outside 19-step contraction (`2^{31} > 3^{19}` -> `(3^{19} n + C) / 2^P < n` for all `P >= 31`, `C < 3^{19}`).
- **Theorems 80–83 & 88–90:** Exact 6-adic CRT pinning (`gcd(2^{57}, 3^M) = 1`), explicit step overtaking bound (`M >= B_0 -> n < 2^{57} * 3^M`), re-entry divisibility lock `(3^M n + C) mod 2^{P+19} = 2^P r`, and resultant pin `(3^M n + C)/2^P mod 2^{19} * 3^M`.
- **Theorems 84–86 & 96:** Exact `7k`-to-`k` integer cushion burn-off (`3^{149k} < 2^{237k}` -> `(3^{149k} n + C) / 2^P < n` for `P >= 237k`), including Case 2A (`k=1`, 7 blocks) and Case 2B (`k=2`, 14 blocks).
- **Theorem 87:** Continuous `1` to `infinity` global closure (`forall n >= 1, reachesOne n`) with zero threshold splits, isolated to `Conjecture_7_16_UniversalOneToInfinityGhostExclusion`.
- **Theorems 91–95 & 97–100:** Zero positive integer boost fixed points (`xi_1, xi_2, xi_3 < 0`), `> 2^{45k+80}` 6-adic CRT modulus surplus per `< 7k` cycle, magnitude-scaled gate capture `k(x) = x/19 + 1` (`n < 2^{19k}`), and general Stage-`n` elimination `3n - 1 < 2^{19n - 1}` across 1 -> infinity.

## 3. Single Remaining Gap (`Conjecture 7.16`) & Binary Anatomy
- **Closed (0 gaps):** Base/strip `[1, 2^{72})`, all odd integers outside `inMod57EightClasses`, all infinite pure climbs (`xi_1, xi_2, xi_3 < 0`), all single exits (`L >= 7k` outside blocks), and Open Lemma B (`K > 93` loops, subsumed under `Conjecture 7.16`).
- **Single Open Gap (`Conjecture 7.16`):** Prove deterministically that no finite integer `n >= 3` in `inMod57EightClasses` (bottom 11 bits `...00010011111`, plus 46-bit Branch B core, plus finite leading `0`-cliff) can chain infinitely many `Boost (k_i) -> Short Fall (L_i <= 7k_i - 1) -> 6-Adic CRT Snap (mod 2^{19} * 3^M)` cycles forever.

## 4. Next Steps
1. **Now (Private Repo):** Continue attacking `Conjecture 7.16` (the `< 7k` 6-adic CRT re-entry barrier) in `BealeCollatz/OrbitFejerCancel.lean`.
2. **Dec 30, 2026 (Original Sandbox):** Once chunk `8,192 / 8,192` completes, paste the final Merkle root from `certificates/gpu_strip_71_72/MANIFEST.json` into `README.md`, run `lake build` and `scripts/audit_gpu_certificates.py`, and publish Paper 1 to **Zenodo** and **arXiv** (`math.NT`).

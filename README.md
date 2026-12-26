# Nonautomatic differences of abelian complexity in binary uniform fixed points

GitHub user dIHlHIb

## Prior work and result

[Blanchet-Sadri, Seita and Wise (2016)](https://doi.org/10.1016/j.tcs.2016.05.046) proved automaticity of three forward differences for binary uniform fixed points when the absolute difference of the zero counts in the two images is different from one. In Section 8, Conjecture 10, they conjecture that the conclusion holds without that restriction. [Allouche, Rampersad, Rigo, Shallit and Stipulanti (2026)](https://arxiv.org/abs/2610.03837) already disproved regularity of abelian complexity for general automatic input. Their binary word is obtained by coding a three-letter fixed point.

This note answers Conjecture 10 in the negative for **all three sequences at once**. The substitution acts directly on two letters. For each integer q ≥ 16, put ones at positions {2, 12} in the image of 0 and {6, 7, 8} in the image of 1, numbering from zero. Fill the other positions of each length-q block with zeros. For q = 16 the blocks are

```text
0 -> 0010000000001000
1 -> 0000001110000000
```

Iterate from 0 to obtain the infinite fixed point. At length n let z_m(n) and z_M(n) be the least and greatest numbers of zeros in any contiguous factor. Let ρ(n) count these factors up to permutation. With Δf(n) = f(n+1) − f(n), none of Δz_m, Δz_M and Δρ is q-automatic. None of z_m, z_M and ρ is q-regular.

## Where the differences change

Start at length 1 and apply n ↦ qn − 2 exactly a times, then n ↦ qn + 2 exactly b times. For positive a and b the forward difference Δρ at the resulting length is 1 if b ≥ 3a and 0 otherwise. With a plus steps followed by b minus steps it is −1 if b ≥ 3a + 2 and 0 otherwise. The proof compares unrestricted windows with windows that have a one at the start and another immediately after the end.

Read the [proof](paper.pdf) or its [LaTeX source](paper.tex).

## Lean proof

[lean/Conjecture10.lean](lean/Conjecture10.lean) proves the result above in Lean 4.19.0 for **every q ≥ 16 and all lengths**. It uses only the library shipped with Lean, no `sorry`, no `native_decide` and no axioms beyond Lean's standard three. Part 1 of the file has all definitions needed to read the statements.

| Theorem | Content |
|---|---|
| `main_theorem` | For every q ≥ 16, the fixed point x starting with 0, and its functions z_m, z_M and ρ, the three differences are not q-automatic and the three functions are not q-regular. |
| `fixed_point_exists`, `fixed_point_unique`, `counts_exist` | The word and the three functions exist, and the word is unique. |
| `conjecture10_false` | Each of the three parts of Conjecture 10, stated for all binary uniform morphisms and their fixed points that start with 0 and contain both letters, is false. |
| `thresholds` | The values of all three differences at the lengths of the previous section, for all a, b ≥ 1. |

[STATUS.md](STATUS.md) lists what the file does not contain.

## Reproduction and use

Run the following command here with Python 3.9 or later. It uses only the standard library.

```sh
python3 -B check.py
```

The program checks the correction table and boundary cases for q from 16 through 64. For each of 16, 17 and 32 it compares direct enumeration at selected lengths with a recursion using **inclusive** factors, then uses that recursion in 72 threshold tests. A successful run ends with `q = 32: direct factors and 72 threshold tests OK`.

With Lean 4.19.0 on PATH, or its absolute path in the variable LEAN, the next command compiles the Lean proof in a temporary directory and checks the axioms used. It takes about 15 seconds and ends with `Lean checks passed.`

```sh
sh check-lean.sh
```

These examples are useful for testing proposed automaticity criteria. A finite run of successful predictions cannot certify an automaton on all lengths. The negative result still allows algorithms for computing particular values, including the recursion used here.

## Limits

No minimality claim is made about 16. The base in the theorem is the substitution length q. The construction does not classify all substitutions with zero-count difference one. The programs check finitely many lengths. The claims for all lengths rest on the proof in the paper and in Lean. The wording of Conjecture 10, and the theorem numbers cited from the 2016 article, rest on a quotation made by one AI review. Later reviews did not see the article itself.

## Review and licence

The proofs, programs and text were produced with heavy use of AI systems. Independent AI reviews rederived the proof and checked the formulas with separate programs. The Lean proof was also written by an AI system. No human expert or journal has reviewed the work. See [STATUS.md](STATUS.md).

[MIT for code and CC BY 4.0 for text](LICENSE).

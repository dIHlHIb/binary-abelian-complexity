# Review status

The research note gives a mathematical proof. Independent AI reviews rederived the proof and tested the formulas with separate programs written from the statement. One of them reported reading the 2016 article and quoted Conjecture 10 from it. The later reviews did not see the article itself and relied on that quotation.

| Claim of the paper | Lean 4.19.0 |
|---|---|
| Theorem 1, all six assertions, every q ≥ 16 | proved, `main_theorem` |
| Existence of the fixed point and of the three functions | proved, `fixed_point_exists`, `counts_exist` |
| Conjecture 10 is false, each of its three parts | proved, `conjecture10_false` |
| Values of the differences at N(a,b) and H(a,b), all a, b ≥ 1 | proved, `thresholds` |
| Zero counts q − 2 and q − 3 of the two blocks | proved, `image_zeros` |
| Primitivity, the digit strings of Section 4, rank over other fields, remarks on the coded example of reference 2 | not in Lean, paper only |
| That the Lean definitions say what the 2016 article means | by comparison with the quotation, cannot be proved in Lean |

In Lean, `Automatic` means that a finite automaton with output reads the ordinary base-q digits, most significant first, with zero written as the single digit 0. `Regular` asks only that finitely many integer sequences generate all sections, so its negation also covers the usual definition. The file includes short checks that both notions are satisfied by nonconstant sequences.

The included Python program checks the local table and sample lengths. The PDF is built from paper.tex with pdfLaTeX.

The proofs, programs and text were produced with heavy use of AI systems, including the Lean proof. No human expert or journal has reviewed the work.

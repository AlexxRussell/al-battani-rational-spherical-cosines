# Rational Angles in the Spherical Law of Cosines

**Alexander J. D. Russell** · [ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460) · Version 1.0.0 · Zenodo DOI: [10.5281/zenodo.25677875](https://doi.org/10.5281/zenodo.25677875)

[Read the paper (PDF)](paper/spherical.pdf) · [LaTeX source](paper/spherical.tex) · [Lean 4.33.1 formalization](lean/) · [Citation metadata](ZENODO_METADATA.json)

## Main Theorem

Let $b, c \in (-\pi/2, \pi/2)$ be signed latitudes, $L \in (0, \pi)$ the longitude difference, and $d \in (0, \pi)$ the angular distance between two points on the unit sphere satisfying the spherical law of cosines:

$$\cos d = \sin b \sin c + \cos b \cos c \cos L.$$

If all four angles $b, c, L, d$ are rational multiples of $\pi$, then either a point lies on the equator ($bc = 0$) or the longitude difference is a right angle ($L = \pi/2$). Removing the two elementary families ($b = c = 0, d = L$ and $bc = 0, L = d = \pi/2$) leaves **exactly twelve ordered nontrivial solutions**, all with coordinates in multiples of $15^\circ$.

This resolves Question 1 of *Forgotten Open Questions II*, motivated by a classical trigonometric computation of al-Battani.

## Proof Idea

Working in the ring of real algebraic integers, the finite orbit of $2\cos\theta$ under the angle-doubling map $x \mapsto x^2 - 2$ yields a 2-adic divisibility obstruction that rules out all nontrivial solutions with $bc \ne 0$ and $L \ne \pi/2$, reducing the remaining cases to a complete elementary classification.

## Formal Verification (Stock Lean 4.33.1)

The complete classification theorem is formally verified in unmodified stock Lean `4.33.1` across `lean/` (`Spherical.lean`, `Classification.lean`, `Parity.lean`, `Traces.lean`, and `RefereeIndependentCheck.lean`), using only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Acknowledgements and Use of Automated Tools

The author directed the investigation, formalization, and verification and takes full responsibility for the mathematical content. Large language models and automated reasoning tools were used to assist with proof search, literature checks, drafting, and Lean 4 formalization. The unmodified Lean 4.33.1 kernel independently checked the classification theorem.

## License

Dual license: CC-BY-4.0 for the manuscript and explanatory prose; MIT (see [LICENSE-CODE.txt](LICENSE-CODE.txt)) for the Lean formalization and scripts.

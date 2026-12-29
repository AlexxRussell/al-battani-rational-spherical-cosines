# Rational angles in the spherical law of cosines

Alexander J. D. Russell · [ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460) · [Paper](https://doi.org/10.5281/zenodo.25677875) · [Lean 4.33.1 release](https://github.com/AlexxRussell/al-battani-rational-spherical-cosines/tree/v1.0.0)

Two points on a sphere have signed latitudes $b,c$, longitude difference $L$ and spherical distance $d$. Suppose all four are rational multiples of $\pi$, with $-\pi/2<b,c<\pi/2$ and $0<L,d<\pi$. When does

$$
\cos d=\sin b\sin c+\cos b\cos c\cos L
$$

hold? This is [Question 1 of Forgotten open questions II](https://github.com/KokunoYumeto/forgotten-open-questions/blob/567cdc41d105e38dda0eb9f6fa9c0b3f4c2dedcf/volume2/source/q01.tex#L74-L82), inspired by a computation of al-Battani.

## The complete list

The two elementary families have $b=c=0$ and $d=L$, or at least one zero latitude and $L=d=\pi/2$. Exactly twelve ordered solutions remain. In this table all entries are in degrees, and $t$ takes the two values $45$ and $-45$.

| Ordered latitudes | Longitude difference | Distance | Count |
| --- | ---: | ---: | ---: |
| $(0,t)$ or $(t,0)$ | 45 | 60 | 4 |
| $(0,t)$ or $(t,0)$ | 135 | 120 | 4 |
| $(t,t)$ | 90 | 60 | 2 |
| $(t,-t)$ | 90 | 120 | 2 |

`Sphere.rational_spherical_cosines` states the equivalence in radians. The two sign choices and the order of the latitudes appear explicitly. The theorem places no restriction on the area of a spherical triangle.

## Why the list closes

For a rational multiple $\theta$ of $\pi$, doubling the angle acts on $2\cos\theta$ by $x\mapsto x^2-2$. Its orbit is finite. [Parity](SphericalProofs/Parity.lean) extracts a divisibility obstruction from this recurrence. [Traces](SphericalProofs/Traces.lean) applies it in the ring of real algebraic integers to show that a latitude must vanish or $L$ must be a right angle. [Classification](SphericalProofs/Classification.lean) solves the remaining products and checks the converse for every row. The right-triangle cases also occur in [Smith's Theorem 2](https://rangevoting.org/WarrenSmithPages/homepage/diophant.pdf#page=3). The proof here derives them independently.

## Verification

[Challenge.lean](Challenge.lean) states the results independently of the [proof library](SphericalProofs.lean). [Solution.lean](Solution.lean) supplies the proofs and prints their axiom dependencies. Only the Challenge contains placeholders. The [comparator configuration](comparator.json) permits only `propext`, `Classical.choice` and `Quot.sound`.

With Elan, Git and bubblewrap on Linux, run the following commands at the repository root. The toolchain and manifest pin Lean and Mathlib to 4.37.1.

```sh
lake exe cache get
lake build
lake comparator --config comparator.json
```

The [GitHub Actions workflow](.github/workflows/palomar.yml) runs Palomar's full mechanical preflight on pushes to `palomar`. [formalization.yaml](formalization.yaml) records provenance, scope, automated assistance and review. The [MIT licence](LICENSE) applies to my Lean code. The original paper retains its own licence.

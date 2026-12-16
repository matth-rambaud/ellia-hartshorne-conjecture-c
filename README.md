# Smooth space curves with no embedded lift to characteristic zero

**Does every smooth space curve lift to characteristic zero if arbitrary ramification is allowed?** The answer is **no in every prime characteristic**, including characteristic two.

[Read the statement](Challenge.lean) · [Read the proof endpoint](Solution.lean) · [See the construction](HartshorneC/Geometric.lean) · [Check the metadata](formalization.yaml)

## The theorem

For every prime $p$ there exist an algebraically closed field $k$ of characteristic $p$ and a closed immersion $i\colon C\hookrightarrow\mathbf P^3_k$ of a nonempty smooth geometrically integral curve with the following property.

For **every** field extension $k\to K$ and **every** characteristic-zero discrete valuation ring $R$ with a surjection $R\to K$, no closed subscheme of $\mathbf P^3_R$ flat over $R$ has embedded special fibre $i_K$. The same embedding also excludes every characteristic-zero Noetherian local domain with such a surjection. No bound on ramification, completeness assumption or choice of coefficient ring enters the statement.

The order of the quantifiers matters. One curve is chosen before the residue extension and the lifting ring. A smooth embedded lift would in particular be flat. The question concerns the embedding. Forgetting the embedding gives a different deformation problem.

### How to read the Lean statement

The declaration compared by [comparator.json](comparator.json) is `HartshorneC.ellia_hartshorne_conjecture_c`. Its only inputs are a natural number and a proof that it is prime. All geometric objects are constructed in the proof.

| Lean expression | Mathematical meaning |
| --- | --- |
| `P3 R` | The base change to $R$ of $\operatorname{Proj}\mathbb Z[X_0,X_1,X_2,X_3]$ with the usual grading |
| `Nonempty C` and `IsClosedImmersion i` | A nonempty closed subscheme of projective three-space |
| `SmoothOfRelativeDimension 1` and `GeometricallyIntegral` | The composite with the structure map is smooth of dimension one and geometrically integral |
| `extended i f` | The pullback of the embedding under the extension of fields |
| `HasFlatEmbeddedLift` | A closed immersion over the lifting ring, flat over its base, and a Cartesian square giving the specified embedded fibre |
| `NoCharZeroLift` and `NoLocalLift` | The two universal nonexistence statements above |

The surjection to the field identifies the residue field. The closed immersion supplies projectivity. The [comparison of projective models](HartshorneC/ProjectiveModel.lean) respects both base maps and coefficient changes. All schemes and geometric predicates in the challenge use Mathlib.

## The proof

The idea is to encode incidences that force the characteristic in the divisor class of a **single smooth curve**. A hypothetical lift supplies just one line bundle. Recovering two separate families of lines from it is the essential step.

### 1. Force the characteristic by incidences

Use the points $(i,0)$ and $(i,1)$ for $i\in\mathbf F_p$ together with the horizontal, vertical and diagonal directions at infinity. Mark the two rows, the vertical lines, the diagonals through $(i,0)$ and $(i+1,1)$, and the line at infinity. Normalizing a lift of the incidences gives a cycle $c_{i+1}=c_i+a$ with $a$ a unit. Going around the cycle gives $pa=0$, hence $p=0$ in the lifting ring. It is important here that this works over local rings with nilpotents.

Choose affine coordinates over an infinite field making the marked abscissae pairwise distinct and the ordinates pairwise distinct. In projective three-space, join the two coordinates of each point on two skew axes. Encode each affine line by a graph of a linear map between the two underlying planes. Appropriate scalars separate the graphs. With the extra join at infinity and the two axes this gives two families $A,B$, each internally disjoint. The crossings record the marked incidences. In the reverse direction, lifted lines and intersection sections recover the cycle.

[Grid](HartshorneC/IncidenceRealizationGrid.lean) · [Line families](HartshorneC/Configuration.lean) · [Normalization](HartshorneC/IncidenceRealizationLift.lean) · [Cyclic obstruction](HartshorneC/Incidence.lean)

### 2. Choose a surface and a curve

Put $Y=A+B$ and $Z=A\cap B$. Choose a smooth hypersurface $S$ of sufficiently high degree $d$ through the lines. Its labelled crossings are reduced rational nodes of the union. The surface construction uses independent coefficients over $\overline{\mathbf F}_p$ and then takes an algebraic closure. It controls smoothness off the lines, on a single line and at crossings.

Two uniform degree bounds give the needed cohomology after arbitrary field extension. In geometric terms, $H^1(S,\mathcal O_S(Y))=0$ and sections of $\omega_S(-Y)$ interpolate the values at $Z$. The implementation uses the equivalent framed evaluation for a pushout of the branch sequence. The bounds are chosen before the generic surface.

For a large twist, choose a smooth geometrically integral member $C$ of $|nH+A-B|$, with $H$ a hyperplane section. The restriction of degree-$d$ forms to the curve is surjective, also after changing fields. A flat lift of the curve over a truncation therefore carries a lift of the equation of $S$. On the lifted hypersurface the curve is Cartier. Twisting its line bundle by $-nH$ lifts $\mathcal O_S(A-B)$.

[Surface](HartshorneC/SurfaceNodes.lean) · [Vanishing](HartshorneC/UniformSurface.lean) · [Interpolation](HartshorneC/DivisorUniformLabelledBound.lean) · [Curve](HartshorneC/DivisorDirectBertini.lean) · [Equation](HartshorneC/SurfaceRecovery.lean) · [Bundle](HartshorneC/BundleRecovery.lean)

### 3. Recover both divisors from their difference

Let $\pi$ be a uniformizer, $e=v_\pi(p)$, and restrict a supposed lift to $R/(\pi^{2e+1})$. Starting with the two equations on the special fibre, suppose they have been recovered modulo $\pi^m$, with $1\le m\le e$. The next step uses terms through order $2m$ on the same thickening.

Write $X,Y'$ for local lifts of the two equations and $z=\pi^m$. In local frames use the expression

$$
\frac{XY'+zT}{(Y')^2}.
$$

The formal proof clears the denominators. The first discrepancies are Čech cocycles with coefficients in $\mathcal O_S(A+B)$. Vanishing of the first cohomology supplies corrections through the orders below $2m$. At order $2m$, the remaining discrepancy restricts to zero on one branch and to a difference of local values $-T^2$ on the other, in the double-pole frames.

The two connecting maps from the branch sequence send the resulting node values to $H^2(S,\mathcal O_S(A+B))$. The overlap cocycle makes their image zero. The Koszul calculation, Serre duality and the interpolation property make this map injective. Thus $T^2$ vanishes at every node. The node rings on the special fibre are fields, so $T$ vanishes there too. Locally $T$ belongs to the ideal of the two branch equations modulo $\pi$. Splitting it into two terms corrects both equations modulo $\pi^{m+1}$. The square has a unit coefficient, so this also works when $p=2$.

[Overlap algebra](HartshorneC/OverlapAlgebra.lean) · [Corrections](HartshorneC/RatioCorrections.lean) · [Last coefficient](HartshorneC/RatioLast.lean) · [Node duality](HartshorneC/NodeDuality.lean) · [Induction](HartshorneC/RatioInduction.lean) · [Gluing](HartshorneC/GlueRecovery.lean)

### 4. Contradict the valuation

After $e$ steps the separate divisors give the marked lines and crossing sections over $R/(\pi^{e+1})$. Step 1 forces $p=0$ there, whereas $v_\pi(p)=e$. This contradiction treats every ramification index. Finally a characteristic-zero Noetherian local domain with positive-characteristic residue field is dominated by a discrete valuation ring. The theorem already permits the resulting extension of the residue field.

[Recovery](HartshorneC/Recovery.lean) · [Finite orders](HartshorneC/PolynomialLift.lean) · [Valuation](HartshorneC/Ramification.lean) · [Local domains](HartshorneC/Specialization.lean) · [Assembly](HartshorneC/Geometric.lean)

## Scope and sources

* Philippe Ellia and Robin Hartshorne, [*Smooth specializations of space curves: questions and examples*](https://books.google.fr/books?id=KI7AcWnNOA4C&pg=PA75), in *Commutative Algebra and Algebraic Geometry*, vol. 206 (1999), pp. 53–79, Conjecture C. We address the question in the arbitrary-ramification embedded lifting formulation supplied for this project. The statement review used that formulation and the project manuscript. Page 75 was unavailable in the book preview during this review.
* Robin Hartshorne, [*Deformation Theory*](https://doi.org/10.1007/978-1-4419-1596-2), Remark 22.3.1 and the discussion following Remark 22.3.2. Obstructing a lift over one fixed unramified ring alone would leave the ramified case open. The proof above uses the valuation of $p$ in each proposed ring.
* The project manuscript *Smooth space curves with no embedded lifting to characteristic zero* (16 December 2026) supplies the direct two-divisor argument. This adaptation uses the smaller two-row configuration, generic coefficients and uniform local formulas. The field in the proof can be transcendental over the prime field. The theorem neither specifies $\mathbf F_p$ as the field of definition nor quantifies over every algebraically closed field of characteristic $p$. It gives no numerical degree or genus.
* The selected declaration does not formalize a statement about Hilbert scheme components, arbitrary non-Noetherian bases or the first Witt lifting step. In particular, when $p=2$ and $e=1$, the contradiction uses length three. It leaves lifting modulo four open for this embedding. The argument is independent of Conjecture B′ and of the separate projection approach.
* The solution builds on [Mathlib](https://github.com/leanprover-community/mathlib4/tree/6b934b0b2183659763bd0716608b0d4dd9a81cb4) and the [Stacks Lean development](https://github.com/AxiomMath/Stacks/tree/0fda22615cc667db43a1f335ab21abba659c976e). For background see the Stacks Project on [Cartier divisors](https://stacks.math.columbia.edu/tag/01WX) and [domination by a DVR](https://stacks.math.columbia.edu/tag/00PH). The project-specific construction and proof live in this repository. No external mathematical assertions are added as axioms.

## Reproduce the check

Install Lean via [elan](https://github.com/leanprover/elan). The toolchain file selects Lean 4.37.0-rc1. Use the committed Lake manifest. A first build of the Stacks dependency can be substantial.

```sh
lake build
lake env lean Solution.lean
python3 scripts/audit.py
```

The second command prints the axiom list of the selected declaration. The expected list contains only `propext`, `Classical.choice` and `Quot.sound`. A build of the proof alone can use `lake build Solution`. The separate `Challenge.lean` file contains one deliberate `sorry` in the statement for Comparator. It is outside the solution's import graph. The solution and its project dependencies contain no proof holes.

The optional [audit script](scripts/audit.py) compares the shared source text, checks the local import graph and requests Lean's transitive axiom reports for 19 declarations. It is a reproducibility check. A separate [manual preflight workflow](.github/workflows/palomar-preflight.yml) runs Palomar's full mechanical verification for a responsible author or maintainer.

## Provenance

Matthieu Rambaud directed the research. OpenAI Codex and delegated agents compared proof routes, developed the Lean code and checked it on research machines. A separate agent reviewed the formulation against the manuscript. This is a machine-checked proof of the displayed Lean statement. No independent human peer review or registry acceptance is claimed. See [formalization.yaml](formalization.yaml) for the scope of the review and automation.

Released under the [Apache License 2.0](LICENSE).

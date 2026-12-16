# Smooth space curves with no embedded lift to characteristic zero

Does every smooth space curve lift to characteristic zero even **if arbitrary ramification is allowed?** The answer is **no in every prime characteristic**, including characteristic two.

[Read the statement](Challenge.lean) · [Read the proof endpoint](Solution.lean) · [Import the proof library](ElliaHartshorneC.lean) · [See the construction](HartshorneC/Geometric.lean) · [Check the metadata](formalization.yaml)

## Corollary 2 of the accompanying notes — the exact statement proved in Lean

In *Smooth space curves with no embedded lifting to characteristic zero*, **Corollary 2** is the statement of [`HartshorneC.ellia_hartshorne_conjecture_c`](Solution.lean). [Challenge.lean](Challenge.lean) gives its independent formulation.

For every prime $p$ there exist an algebraically closed field $k$ of characteristic $p$, a nonempty scheme $C$ and a closed immersion $i\colon C\hookrightarrow\mathbf P^3_k$ such that $C$ is smooth of dimension one over $k$ and geometrically integral. The same embedding satisfies both assertions below.

For every field extension $f\colon k\hookrightarrow K$ and every surjective ring homomorphism $R\twoheadrightarrow K$, no closed immersion $j\colon\mathcal X\hookrightarrow\mathbf P^3_R$ with $\mathcal X$ flat over $R$ has embedded special fibre $i_K$ in either of the following cases.

1. $R$ is a discrete valuation ring of characteristic zero, with arbitrary ramification.
2. $R$ is a Noetherian local integral domain of characteristic zero.

### Why Theorem 1 of the notes implies Corollary 2

Theorem 1 constructs a smooth geometrically integral curve $C_0$ over $\mathbf F_p$ and rules out embedded lifting over any integral scheme of generic characteristic zero after every field extension. Take $k=\overline{\mathbf F}_p$ and $C=(C_0)_k$. For either class of rings, $\operatorname{Spec}R$ is integral, its generic field has characteristic zero, and the surjection identifies its residue field with $K$. A proposed lift of $i_K$ would therefore lift $(C_0)_K$ over that integral scheme, contradicting Theorem 1.

The Lean proof establishes Corollary 2 directly over an algebraically closed field. The prime-field construction and the Hilbert scheme assertion of Theorem 1 lie outside the Lean declaration.

### Why Corollary 2 implies Ellia and Hartshorne’s Conjecture C

This deduction from `NoLocalLift` is given in §1.4 of the notes. It is outside the Lean formalization. Fix $p$ and take $k,C,i$ from Corollary 2. A proposed flat embedded lifting over an integral scheme $T$ at a point $t$ gives one over $B=\mathcal O_{T,t}$, a characteristic-zero local domain with residue field $k$. If $B$ is Noetherian this already contradicts Corollary 2 with $K=k$.

For arbitrary $B$, take a valuation ring $V$ of its fraction field dominating $B$. Its residue field $K$ extends $k$. The pulled-back family has special fibre $i_K$ and is [of finite presentation](https://stacks.math.columbia.edu/tag/053E). Write $V$ as the directed union of its finitely generated $\mathbf Z$-subalgebras. Descend the [family and its map to projective space](https://stacks.math.columbia.edu/tag/01ZL), the [closed immersion](https://stacks.math.columbia.edu/tag/01ZP) and [flatness](https://stacks.math.columbia.edu/tag/04AI) to one such subalgebra $A$.

The image of $A$ in $K$ may be too small. Choose a [Cohen ring](https://stacks.math.columbia.edu/tag/0328) $W$ with residue field $K$. Localize $A\otimes_{\mathbf Z}W$ at the kernel of its natural surjection to $K$. The resulting ring $D$ is Noetherian and flat over $W$ because $A$ is of finite type and torsion-free over $\mathbf Z$. Hence $D[1/p]$ is nonzero. Quotient $D$ by a prime avoiding $p$ to obtain a characteristic-zero Noetherian local domain $R$ with residue field $K$. The map $A\to R\to K$ is the original $A\to V\to K$, so the descended family over $R$ has embedded special fibre $i_K$. This contradicts Corollary 2.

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

In [Challenge.lean](Challenge.lean), `red : R →+* K` is a unital ring homomorphism. The next hypothesis, `Function.Surjective red`, makes its kernel a maximal ideal. Since $R$ is local, this ideal is $\mathfrak m_R$. Thus $K\simeq R/\mathfrak m_R$ has characteristic $p$. The inclusion $k\hookrightarrow K$ extends the field of definition of the special fibre. The generic fibre is over $\operatorname{Frac}(R)$, which has characteristic zero.

The closed immersion supplies projectivity. The [comparison of projective models](HartshorneC/ProjectiveModel.lean) respects both base maps and coefficient changes. All schemes and geometric predicates in the challenge use Mathlib.

## The Lean proof of Corollary 2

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

## The separate Hilbert scheme formulation of Conjecture C

Ellia and Hartshorne allow a flat family of closed subschemes in $\mathbf P^3_T$ over an integral scheme $T$ whose generic point has characteristic zero. The following **informal argument** deduces their conclusion from the Lean theorem. It uses the Hilbert scheme and its universal family, which lie outside the Lean declaration.

Let $\mathcal H$ be the Hilbert scheme of $\mathbf P^3_{\mathbf Z}$ for the Hilbert polynomial of $C$, and let $x$ be the image of the given $k$-point. Suppose that $x$ lies in the closure of the characteristic-zero fibre. Since $\mathcal H$ is Noetherian, some characteristic-zero point $\eta$ specializes to $x$. For example, take the generic point of a horizontal irreducible component through $x$.

The point $x$ need not have residue field $k$. Choose a [Cohen ring](https://stacks.math.columbia.edu/tag/0328) $W$ with residue field $k$. The map $\mathcal H_W\to\mathcal H$ is flat because $W$ is torsion-free over $\mathbf Z$. The given curve defines a $k$-rational point $x'$ of the special fibre over $x$. By [lifting generalizations along flat morphisms](https://stacks.math.columbia.edu/tag/03HV), some $\eta'$ over $\eta$ specializes to $x'$. The local ring at $x'$ of the reduced closure of $\eta'$ in $\mathcal H_W$ is a characteristic-zero Noetherian local domain with residue field $k$. Pulling back the universal family gives the forbidden embedded lift.

Consequently every component through $x$ is vertical over $p$ and contains a smooth geometrically integral curve. Any embedded lifting over an integral scheme would put $x$ in the horizontal closure. Indeed, take a valuation ring of the function field dominating the local ring at the given point. Over that ring the pulled-back family is [of finite presentation](https://stacks.math.columbia.edu/tag/053E) by flatness and finite type. Its Hilbert map specializes a characteristic-zero point to $x$.

These two directions also explain the field quantifier. For any smooth witness, passing to an algebraic closure leaves the underlying Hilbert point unchanged. Thus the existence statement is equivalent with or without the requirement that the field be algebraically closed.

One can also obtain a witness over **some finite extension** of $\mathbf F_p$ by ordinary algebraic geometry. Restrict the universal family to the reduced closure of $x$ in $\mathcal H_{\mathbf F_p}$ and remove the horizontal components of $\mathcal H$ there. The generic fibre is geometrically integral and smooth because this holds after extending to $k$. After shrinking, the fibres are [geometrically irreducible](https://stacks.math.columbia.edu/tag/0559) and smooth, using [the fibre criterion](https://stacks.math.columbia.edu/tag/01V9) and properness to remove the image of the nonsmooth locus. Their common Hilbert polynomial has degree one. A closed point in this nonempty open has [finite residue field](https://stacks.math.columbia.edu/tag/00FV) and still lies outside the horizontal closure. Any characteristic-zero lift after a field extension would put it back in that closure. This argument gives no bound on the residue degree and does not establish descent to $\mathbf F_p$.

## Scope and sources

* Philippe Ellia and Robin Hartshorne, [*Smooth specializations of space curves: questions and examples*](https://books.google.fr/books?id=KI7AcWnNOA4C&pg=PA75), in *Commutative Algebra and Algebraic Geometry*, vol. 206 (1999), pp. 53–79, Conjecture C, p. 75. The printed conjecture asks for examples over a field in each positive characteristic and interprets the problem via the Hilbert scheme. The same page proposes an approach using Conjecture B′. Here the containing surface is smooth and the obstruction comes from a divisor class.
* The project manuscript *Smooth space curves with no embedded lifting to characteristic zero* (16 December 2026) supplies the direct two-divisor argument. This adaptation uses the smaller two-row configuration, generic coefficients and uniform local formulas. The field in the proof can be transcendental over the prime field. The theorem neither specifies $\mathbf F_p$ as the field of definition nor quantifies over every algebraically closed field of characteristic $p$. It gives no numerical degree or genus.
* The selected declaration does not formalize a statement about Hilbert scheme components or arbitrary non-Noetherian bases. The argument is independent of Conjecture B′ and of the separate projection approach.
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

To compare the elaborated statements and replay the proof locally, run the following commands after a build. Allow several gigabytes for the temporary exports. The export list includes the theorem, permitted axioms and the kernel constants required by [the pinned Lake Comparator](https://github.com/leanprover/lean4/blob/v4.37.0-rc1/src/lean/lake/Lake/CLI/Check.lean#L633-L693).

```sh
out=$(mktemp -d)
for file in Challenge Solution; do
  lake env leanexport "$file" -- Quot Quot.mk Quot.lift Quot.ind \
    HartshorneC.ellia_hartshorne_conjecture_c propext Quot.sound Classical.choice \
    Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble \
    Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList \
    Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam \
    semiOutParam outParam > "$out/$file.ndjson"
done
lake comparator --config comparator.json \
  --challenge-from-export "$out/Challenge.ndjson" \
  --solution-from-export "$out/Solution.ndjson"
lake env con-ron --verified --jobs=8 "$out/Solution.ndjson"
```

These commands use local exports. Palomar builds and protects its own copies independently.

## Provenance

Matthieu Rambaud directed the research. OpenAI Codex and delegated agents compared proof routes, developed the Lean code and checked it on research machines. A separate agent reviewed the formulation against the manuscript. This is a machine-checked proof of the displayed Lean statement. No independent human peer review or registry acceptance is claimed. See [formalization.yaml](formalization.yaml) for the scope of the review and automation.

Released under the [Apache License 2.0](LICENSE).

# Morel's Lemma 1.43: the surjectivity for every y₀ smooth over a perfect field

Morel, *A¹-algebraic topology over a field*, manuscript: Lemma 1.43 (pp. 54–55), Lemma 2.43 of the book; correction `morel_2012_lemma_1_43_gap`. Our argument; a second reader (the same model, without this conclusion) could not break it, no mathematician has refereed it.

**Statement.** k perfect, X = Spec A local, essentially smooth over k, of dimension 2, closed point z, field of functions F; y₀ a point of codimension 1 whose closure is smooth over k. M_* satisfies the axioms Morel assumes at that place. Then
M_*(F)/M_*(X) → ⊕_{y ≠ y₀} H¹_y(X; M_*) is onto.

**The gap.** Morel reduces by Gabber's lemma to a localization of A¹_U, U = Spec O_v with uniformizer π, and there, if y₀ is not the special fibre, uses (B4)(ii), which asks π to stay a uniformizer of y₀.

**Idea.** Choose the projection so that y₀ *is* the special fibre. Then only Axiom (HA) is used on A¹_U.

Take α in the right-hand side, supported on y₁, …, y_r ≠ y₀.

1. *Base field.* Lift a separating transcendence basis of κ(z)/k to A; A contains the field k' of rational functions in it, X is essentially smooth over k', and κ(z)/k' is finite separable. So z is a closed point of a smooth affine surface S over k' with A = O_{S,z}. Write k for k'.
2. *Coordinates.* Shrink S so that a function s on S has zero set the closure of y₀ near z, with s part of a regular system of parameters (s, w) at z (y₀ is regular at z). Let Z be the closure of y₁ ∪ … ∪ y_r in S; its components pass through z and none lies in {s = 0}, so Z ∩ {s = 0} is finite: z and points w_j. Let θ generate κ(z) over k, with minimal polynomial Q.
3. Take t₁ on S with t₁(z) = θ, with Q(t₁) ∉ (s) + m_z² (replace t₁ by t₁ + w if needed: Q'(θ) ≠ 0), and with Q(t₁(w_j)) ≠ 0 for all w_j (interpolation at finitely many closed points; such a value always exists, 0 if deg Q ≥ 2 and θ + 1 if Q = T − θ). Take a finite map g₀ : Z → A¹ and a polynomial P vanishing at g₀(z) and all g₀(w_j); g a function on S restricting to P∘g₀ on Z. Put t = t₁ + g^N with N ≥ 2 large. Then t agrees with t₁ to first order at z and in value at the w_j, and t|_Z : Z → A¹ is finite, since for large N it has a pole at every point at infinity of Z.
4. f = (s, t) : S → A² = A¹_{k[s]} × t. At z: f(z) = (s, Q(t)) has residue field κ(z), and (s, Q(t)) = m_z. So f is étale at z with trivial residue extension. Put U = Spec k[s]_{(s)}; then f maps X to the localization V of A¹_U at x_z = f(z), essentially étale.
5. f|_Z is finite (t|_Z is), f⁻¹(x_z) ∩ Z = {z} by the choice of the t₁(w_j), and at z it is unramified with trivial residue extension. So by Nakayama f|_Z is a closed immersion over a neighbourhood of x_z: Z ≅ C := f(Z) there. Since f is étale at z with trivial residue extension, the henselizations of f⁻¹C and C at z and x_z agree, hence f⁻¹C = Z near z.
6. f⁻¹(special fibre of A¹_U) = {s = 0} = closure of y₀.
7. *Conclusion.* By 5, H¹_{y_i}(X) ≅ H¹_{f(y_i)}(V) for i ≥ 1. On V, Axiom (HA), with the data (D4)(iii) for essentially étale maps, gives g ∈ M_*(k(s)(t)) whose residues at the points of codimension 1 of V other than the special fibre are the α_i at f(y_i) and 0 elsewhere. Then f*g ∈ M_*(F) has, at a point y ≠ y₀ of X, the residue of g at f(y), pulled back: y does not lie over the special fibre by 6, and if f(y) = f(y_i) then y = y_i by 5. So f*g maps to α. ∎

Morel's own reduction uses the same square; only the choice of the coordinates differs. For a finite field nothing changes: the choices in step 3 are interpolation and a high power, not a generic projection.

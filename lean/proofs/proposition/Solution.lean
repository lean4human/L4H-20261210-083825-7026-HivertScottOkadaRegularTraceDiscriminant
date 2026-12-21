-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S0.Certificates.Combinatorics.OkadaDiscriminantRefutation

open D5.S0.Certificates.Combinatorics.OkadaDiscriminantRefutation

/-- The two encodings specify exactly the same defining relation on the free algebra. -/
private theorem okadaDefiningPairs_eq (N : ℕ) (𝕂 : Type) [Field 𝕂]
    (X : Fin (N-1) → 𝕂) (Y : Fin (N-2) → 𝕂) :
    Relations N 𝕂 X Y = OkadaDiscriminantTarget.definingPairs N 𝕂 X Y := by
  funext a b
  apply propext
  unfold OkadaDiscriminantTarget.definingPairs
  constructor
  · intro h
    cases h with
    | square i => exact Or.inl ⟨i, rfl, rfl⟩
    | commute i j hij => exact Or.inr (Or.inl ⟨i, j, hij, rfl, rfl⟩)
    | sandwich i hi => exact Or.inr (Or.inr ⟨i, hi, rfl, rfl⟩)
  · intro h
    rcases h with ⟨i, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
    · exact Relations.square i
    · exact Relations.commute i j hij
    · exact Relations.sandwich i hi

/-- The restated arc test is the upstream one. -/
private theorem okadaHasArc_eq :
    OkadaDiscriminantTarget.hasArc = hasArc := rfl

/-- The restated flattening recursion agrees with the upstream one, step by step. -/
private theorem okadaFlattenWord_eq (n : ℕ) (arcs : List (ℤ × ℕ × ℤ)) :
    OkadaDiscriminantTarget.flattenWord n arcs = flattenWord n arcs := by
  induction n generalizing arcs with
  | zero => rfl
  | succ n ih =>
    rw [OkadaDiscriminantTarget.flattenWord, flattenWord]
    simp only [ih, okadaHasArc_eq]
    rfl

/-- Finite sums over the whole type do not depend on the chosen `Fintype` instance. -/
private theorem sum_univ_inst {α M : Type*} [AddCommMonoid M] {f₁ f₂ : Fintype α}
    (g : α → M) :
    @Finset.sum α M _ (@Finset.univ α f₁) g = @Finset.sum α M _ (@Finset.univ α f₂) g := by
  rw [Subsingleton.elim f₁ f₂]


open scoped Classical in
/-- Diagram coordinates do not depend on the chosen `Fintype` instance of the index type. -/
private theorem coef_irrel {α M K : Type*} {_ : Semiring K} {_ : AddCommMonoid M}
    {_ : Module K M} {f₁ f₂ : Fintype α} (e : α → M) (z : M) (D : α) :
    (if h : Function.Bijective (@Fintype.linearCombination α M K f₁ _ _ _ e) then
        (LinearEquiv.ofBijective (@Fintype.linearCombination α M K f₁ _ _ _ e) h).symm z D
      else 0) =
      (if h : Function.Bijective (@Fintype.linearCombination α M K f₂ _ _ _ e) then
        (LinearEquiv.ofBijective (@Fintype.linearCombination α M K f₂ _ _ _ e) h).symm z D
      else 0) := by
  cases Subsingleton.elim f₁ f₂
  rfl

/-- The fixed refutation answers Conjecture 7.9 in the same quotient and cell basis. -/
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply D5.S0.Certificates.Combinatorics.OkadaDiscriminantRefutation.result
  intro N hN 𝕂 _ X Y
  have h' : OkadaDiscriminantTarget.identity N 𝕂
      (OkadaDiscriminantTarget.definingPairs N 𝕂 X Y) := h N hN 𝕂 X Y
  rw [← okadaDefiningPairs_eq N 𝕂 X Y] at h'
  unfold OkadaDiscriminantTarget.identity at h'
  have hreg : OkadaDiscriminantTarget.regularGram N 𝕂 (Relations N 𝕂 X Y) =
      regularGram N 𝕂 X Y := rfl
  have helem : OkadaDiscriminantTarget.diagramElement N 𝕂 (Relations N 𝕂 X Y) =
      diagramElement N 𝕂 X Y := by
    funext D
    unfold OkadaDiscriminantTarget.diagramElement diagramElement
    rw [okadaFlattenWord_eq]
    rfl
  have hcoef : OkadaDiscriminantTarget.diagramCoefficient N 𝕂 (Relations N 𝕂 X Y) =
      diagramCoefficient N 𝕂 X Y := by
    funext D z
    unfold OkadaDiscriminantTarget.diagramCoefficient diagramCoefficient
    rw [helem]
    exact coef_irrel _ _ _
  have hact : ∀ (S : OkadaDiscriminantTarget.FibonacciSet N)
      (z : OkadaDiscriminantTarget.Presented N 𝕂 (Relations N 𝕂 X Y))
      (v : OkadaDiscriminantTarget.CellHalf N S → 𝕂),
      OkadaDiscriminantTarget.cellAction N 𝕂 (Relations N 𝕂 X Y) S z v =
        cellAction N 𝕂 X Y S z v := by
    intro S z v
    funext H
    unfold OkadaDiscriminantTarget.cellAction cellAction
    rw [hcoef, helem]
    exact sum_univ_inst _
  rw [hreg] at h'
  convert h' using 5
  case a.e'_5.e'_1 => rfl
  case a.e'_6 => rfl
  case a.e'_5.e'_6 =>
    apply heq_of_eq
    funext H K
    unfold cellGram cellForm OkadaDiscriminantTarget.cellGram OkadaDiscriminantTarget.cellForm
    rw [hact, helem]
    rfl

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

/-- The fixed refutation answers Conjecture 7.9 in the same quotient and cell basis. -/
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply D5.S0.Certificates.Combinatorics.OkadaDiscriminantRefutation.result
  intro N hN 𝕂 _ X Y
  have h' : OkadaDiscriminantTarget.identity N 𝕂
      (OkadaDiscriminantTarget.definingPairs N 𝕂 X Y) := h N hN 𝕂 X Y
  rw [← okadaDefiningPairs_eq N 𝕂 X Y] at h'
  exact h'

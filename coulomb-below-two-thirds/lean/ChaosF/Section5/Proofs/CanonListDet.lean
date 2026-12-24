module
public import ChaosF.Section5.Proofs.CanonListSplit

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory CoulombCutoff RepulsiveChaos

/-- Deterministic consequences of the two row tests. All traces of the
small-vs-large split are confined to this finite algebra. -/
theorem canon_list_det {N : ℕ} (H P Q : Phase → Phase → ℝ)
    (hEq : ∀ z z',H z z'=P z z'+Q z z')
    (hPsym : ∀ z z',P z z'=P z' z) (hQsym : ∀ z z',Q z z'=Q z' z)
    (Z : Config N) (D : Finset (Fin N)) (M ε A : ℝ)
    (hM : 0≤M) (hε : 0≤ε) (hA : 0≤A)
    (hcap : ∀ i j,|P (Z i) (Z j)|≤M)
    (hrow : ∀ i,∑ j ∈ Dᶜ.erase i,|P (Z i) (Z j)|≤ε)
    (hlarge : ∀ S : Finset (Fin N),(Sᶜ.card:ℝ)≤A → ∀ i,|∑ j∈S.erase i,Q (Z i) (Z j)|≤ε) :
    (∀ S : Finset (Fin N),((D∪Sᶜ).card:ℝ)≤A →
      |pairSum S H Z-pairSum Finset.univ H Z|≤3*A*ε+2*A^2*M) ∧
    (∀ S⊆Dᶜ,(Sᶜ.card:ℝ)≤A →
      |pairSum S H Z-pairSum Dᶜ H Z|≤A*(2*ε)) := by
  have hsym (z z' : Phase) : H z z'=H z' z := by rw [hEq,hEq,hPsym,hQsym]
  let P' : Phase → Phase → ℝ := P
  -- Finite removal only evaluates P at supplied marks. Extend its cap
  -- to all phases without changing any of those values.
  let P₀ : Phase → Phase → ℝ := fun z z'=>max (-M) (min M (P z z'))
  have hP₀ (i j : Fin N) : P₀ (Z i) (Z j)=P (Z i) (Z j) := by
    obtain ⟨ha,hb⟩ := abs_le.mp (hcap i j)
    unfold P₀
    rw [min_eq_right hb,max_eq_right ha]
  have hP₀sym (z z' : Phase) : P₀ z z'=P₀ z' z := by unfold P₀; rw [hPsym]
  have hP₀cap (z z' : Phase) : |P₀ z z'|≤M := abs_le.mpr
    ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have hP₀row (i : Fin N) : ∑ j∈Dᶜ.erase i,|P₀ (Z i) (Z j)|≤ε := by simp only [hP₀]; exact hrow i
  have hPair (S : Finset (Fin N)) :
      pairSum S H Z=pairSum S (fun z z'=>P₀ z z'+Q z z') Z := by
    unfold pairSum
    simp only [hP₀,hEq]
  constructor
  · intro S hS
    rw [hPair S,hPair Finset.univ]
    refine canon_full_change P₀ Q hP₀sym hQsym Z D S M ε A hM hε hA hP₀cap hP₀row hS ?_
    intro L hL i
    apply hlarge L ?_ i
    have hsubset : Lᶜ⊆D∪Sᶜ := Finset.Subset.trans (Finset.compl_subset_compl.mpr hL) Finset.subset_union_right
    exact (by exact_mod_cast Finset.card_le_card hsubset : (Lᶜ.card:ℝ)≤(D∪Sᶜ).card).trans hS
  · intro S hS hSc
    have hrows (L : Finset (Fin N)) (hSL : S⊆L) (hLD : L⊆Dᶜ) (i : Fin N) :
        |∑ j ∈ L.erase i,H (Z i) (Z j)|≤2*ε := by
      simp only [hEq,Finset.sum_add_distrib]
      refine (abs_add_le _ _).trans ?_
      have hsmall : |∑ j∈L.erase i,P (Z i) (Z j)|≤ε :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase _ hLD) (fun j _ _=>abs_nonneg _)).trans (hrow i))
      have hbig := hlarge L ((by exact_mod_cast Finset.card_le_card (Finset.compl_subset_compl.mpr hSL) :
        (Lᶜ.card:ℝ)≤Sᶜ.card).trans hSc) i
      linarith
    have h := canon_signed_between H hsym Z Dᶜ S hS (2*ε) (by positivity) hrows
    rw [abs_sub_comm] at h
    have hcard : (Dᶜ.card:ℝ)-(S.card:ℝ)≤A := by
      have hD : (Dᶜ.card:ℝ)≤N := by exact_mod_cast (show Dᶜ.card≤N by simpa using Finset.card_le_univ Dᶜ)
      have he : (Sᶜ.card:ℝ)+(S.card:ℝ)=N := by
        have hh := Finset.card_compl_add_card S
        rw [Fintype.card_fin] at hh
        exact_mod_cast hh
      linarith
    exact h.trans (mul_le_mul_of_nonneg_right hcard (by positivity))

end ChaosF.Proofs

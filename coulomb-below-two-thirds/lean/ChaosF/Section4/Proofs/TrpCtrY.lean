module
public import ChaosF.Section4.Proofs.TrpCtrX
public import ChaosF.Section4.Proofs.TrpCtrW
public import ChaosF.Section4.Proofs.TrpRowsS
public import ChaosF.Section4.Proofs.TrpPassC
public import ChaosF.Section4.Proofs.TrpPassTop
public import ChaosF.Section4.Proofs.PriceDyad
public import ChaosF.Section4.Proofs.PriceExteriorRow

/-! # `triple_sum_test`, the centred part: the premises of the conditional estimate `ctrImp` (helper prefix `ctr_`) -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
open scoped ENNReal

/-- (d) The premises of `ctrImp` for a good colouring `c` and an omitted list `D ⊇ D₀`. -/
theorem ctr_d {N : ℕ} {pad Cf cf T CK : ℝ} {E : Env} {χ : ℝ → ℝ} {K : Pos → Pos} {back : Bool}
    {g : Phase → Phase → ℝ} {I : Step N}
    (hE : E.Good pad Cf cf) (hT : E.T = T) (H : TrpHyp I E T CK K g) (hN : 2 ≤ N)
    (hbig : 32 + 2 * Cf ≤ (N : ℝ)) (hχ : RadialCutoff χ) (c : Fin N → Bool)
    (D D₀ : Finset (Fin N)) (hD₀ : D₀ ⊆ D) (Z : Config N)
    (L A0 V Q0 D₁ W₂ : ℝ) (hQ0 : Q0 ≤ L * I.h) (hV : A0 + V ≤ L * I.h * a0 (Step.dFlat N) N)
    (hD1 : D₁ = L * |charge N| * I.h ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ)))
    (hW2 : W₂ = L * N * trpW I E * D₁)
    (hrow : ∀ i, ∑ l ∈ (Finset.univ \ D₀).erase i, trpV I E χ K back g (Z i) (Z l) ≤ L * trpW I E)
    (hgram : ∀ i, ∑ l ∈ D₀ᶜ, trpGram I E χ K back g (Z i) (Z l) ≤ W₂)
    (hD : ∀ z, I.h * ∫ t, (∫ w, ‖trpM I E χ K back g t z w‖ ∂(RepulsiveChaos.markLaw E.f (I.from' back)))
      ∂(trpNu I) ≤ D₁)
    (hext : ∑ i, priceExtS I E χ (Step.dFlat N) back (priceFirst c) Z i ^ 2 ≤ Q0)
    (hA0 : ∀ i, priceExtS I E χ (iv_r N) back (priceFirst c) Z i ≤ A0)
    (hEe : ∀ i, i ∉ D₀ → priceExtS I E χ (Step.dFlat N) back (priceFirst c) Z i ≤
      priceExtS I E χ (iv_r N) back (priceFirst c) Z i + V)
    (hn1 : (L * I.h * a0 (Step.dFlat N) N) * (L * trpW I E + N * D₁) ≤ I.h * (N : ℝ) ^ (-(20000 * eta)))
    (hn2 : (L * I.h) * (L * N * trpW I E * D₁ + 3 * (N : ℝ) ^ 2 * D₁ ^ 2) ≤
      (N : ℝ) ^ (100315 * eta - 20000 * eta) * I.h ^ 2) :
    (∀ j ∈ Dᶜ.filter (fun j => c j = false), |ctrX I E χ K back g c Dᶜ Z j| ≤ I.h * (N : ℝ) ^ (-(20000 * eta))) ∧
      trpVar (RepulsiveChaos.markLaw E.f (I.from' back)) (trpNu I) (trpM I E χ K back g)
        (fun Z t i => trpP I E χ back (priceFirst c) Z t i) I.h
        (Dᶜ.filter (fun i => c i = true)) (Dᶜ.filter (fun j => c j = false)) Z ≤
        (N : ℝ) ^ (100315 * eta - 20000 * eta) * I.h ^ 2 := by
  have htE : I.InTime E.T := by rw [hT]; exact H.time
  have hεf := trp_eps_facts hE.beta (by omega : 1 ≤ N)
  have hR := trp_dflat_facts hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  have hI : I.h = scH N := H.inner.1
  have hh : 0 < I.h := by rw [hI, trp_scH_eq]; exact Real.rpow_pos_of_pos hN0 _
  have hC : 0 ≤ CK := ctr_CK hεf.1 H.kernel
  haveI := ctr_prob hE I htE back
  obtain ⟨MB, hMB⟩ := ctr_data hE htE hχ back H.kernel hC hεf.1 hεf.2.1 hεf.2.2.1 hεf.2.2.2 H.bound
    H.meas hN (hbig) hR.1 hR.2 hh
  have hdat := hMB c Dᶜ
  have hW0 := trp_W_nonneg hE.beta (by omega : 1 ≤ N) I hh.le
  have hQ0nn : 0 ≤ Q0 := le_trans (Finset.sum_nonneg fun i _ => sq_nonneg _) hext
  have hL0 : 0 ≤ L := by
    by_contra hneg
    push_neg at hneg
    have := mul_neg_of_neg_of_pos hneg hh
    linarith
  have hD1nn : 0 ≤ D₁ := by
    rw [hD1]
    exact mul_nonneg (mul_nonneg (mul_nonneg hL0 (abs_nonneg _)) (sq_nonneg _))
      (Real.rpow_nonneg hεf.1.le _)
  have hW2nn : 0 ≤ W₂ := by
    rw [hW2]; exact mul_nonneg (mul_nonneg (mul_nonneg hL0 (Nat.cast_nonneg _)) hW0) hD1nn
  have ha0 := trp_a0_nonneg hN
  have hpos : ∀ i, 0 ≤ priceExtS I E χ (Step.dFlat N) back (priceFirst c) Z i := fun i => by
    unfold priceExtS
    exact price_dyad_nonneg _ _ _ _ _ (by positivity) i
  set A := Dᶜ.filter (fun i => c i = true) with hAdef
  set B := Dᶜ.filter (fun j => c j = false) with hBdef
  set D₀' := D₀ with hD₀def
  have hsub : A ⊆ D₀ᶜ := fun i hi => by
    have hiD : i ∈ Dᶜ := (Finset.mem_filter.1 hi).1
    exact Finset.compl_subset_compl.2 hD₀ hiD
  have hrowD : ∀ j ∈ B, ∑ i ∈ A, trpV I E χ K back g (Z j) (Z i) ≤ L * trpW I E := by
    intro j hj
    have hjc : c j = false := (Finset.mem_filter.1 hj).2
    have hsub2 : A ⊆ (Finset.univ \ D₀).erase j := by
      intro i hi
      have hi' := Finset.mem_filter.1 hi
      have hij : i ≠ j := fun h => by rw [h, hjc] at hi'; exact Bool.noConfusion hi'.2
      have hiD : i ∉ D₀ := fun h => (Finset.mem_compl.1 hi'.1) (hD₀ h)
      exact Finset.mem_erase.2 ⟨hij, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hiD⟩⟩
    calc ∑ i ∈ A, trpV I E χ K back g (Z j) (Z i)
        ≤ ∑ l ∈ (Finset.univ \ D₀).erase j, trpV I E χ K back g (Z j) (Z l) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun l _ _ => trp_V_nonneg hh.le _ _
      _ ≤ L * trpW I E := hrow j
  have hgramD : ∀ i ∈ A, ∑ l ∈ A, (N : ℝ) * ∫ u, trpV I E χ K back g (Z i) u *
      trpV I E χ K back g (Z l) u ∂(RepulsiveChaos.markLaw E.f (I.from' back)) ≤ W₂ := by
    intro i _
    calc ∑ l ∈ A, (N : ℝ) * ∫ u, trpV I E χ K back g (Z i) u *
          trpV I E χ K back g (Z l) u ∂(RepulsiveChaos.markLaw E.f (I.from' back))
        ≤ ∑ l ∈ D₀ᶜ, trpGram I E χ K back g (Z i) (Z l) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ _ =>
            mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun u =>
              mul_nonneg (trp_V_nonneg hh.le _ _) (trp_V_nonneg hh.le _ _))
      _ ≤ W₂ := hgram i
  have hs₀ : ∀ i ∈ A, priceExtS I E χ (Step.dFlat N) back (priceFirst c) Z i ≤ L * I.h * a0 (Step.dFlat N) N := by
    intro i hi
    have hiD : i ∉ D₀ := fun h => (Finset.mem_compl.1 (Finset.mem_filter.1 hi).1) (hD₀ h)
    calc priceExtS I E χ (Step.dFlat N) back (priceFirst c) Z i
        ≤ priceExtS I E χ (iv_r N) back (priceFirst c) Z i + V := hEe i hiD
      _ ≤ A0 + V := by linarith [hA0 i]
      _ ≤ L * I.h * a0 (Step.dFlat N) N := hV
  have hQ : ∑ i ∈ A, priceExtS I E χ (Step.dFlat N) back (priceFirst c) Z i ^ 2 ≤ Q0 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _).trans hext
  have hs00 : 0 ≤ L * I.h * a0 (Step.dFlat N) N := mul_nonneg (mul_nonneg hL0 hh.le) ha0
  obtain ⟨h1, h2⟩ := ctr_det I.h hh.le hdat (fun z w => trpV I E χ K back g z w)
    (fun _ _ => rfl) (fun z w => trp_V_symm H w z) Z
    (fun i => priceExtS I E χ (Step.dFlat N) back (priceFirst c) Z i)
    (fun i _ t => ctr_p hE htE hχ back hN hbig hh (priceFirst c) Z t i) D₁ (L * trpW I E) W₂
    (L * I.h * a0 (Step.dFlat N) N) Q0 hD (fun i hi => hs₀ i hi) hpos hrowD hQ hgramD hs00 hW2nn
  constructor
  · intro j hj
    calc |ctrX I E χ K back g c Dᶜ Z j| ≤ L * I.h * a0 (Step.dFlat N) N * (L * trpW I E + N * D₁) :=
          h1 j hj
      _ ≤ I.h * (N : ℝ) ^ (-(20000 * eta)) := hn1
  · calc _ ≤ Q0 * (W₂ + 3 * (N : ℝ) ^ 2 * D₁ ^ 2) := h2
      _ ≤ (L * I.h) * (W₂ + 3 * (N : ℝ) ^ 2 * D₁ ^ 2) :=
          mul_le_mul_of_nonneg_right hQ0 (add_nonneg hW2nn (by positivity))
      _ = (L * I.h) * (L * N * trpW I E * D₁ + 3 * (N : ℝ) ^ 2 * D₁ ^ 2) := by rw [hW2]
      _ ≤ (N : ℝ) ^ (100315 * eta - 20000 * eta) * I.h ^ 2 := hn2

end ChaosF.Proofs

module

public import ChaosF.Barrier.BootKey

/-! # Section 13, B2(c): the bootstrap closes (first exit). -/

@[expose] public section

namespace ChaosF.BarrierProofs

open MeasureTheory Set Filter Classical
open scoped ENNReal Topology

/-- The bootstrap closes: the strict bounds hold on all of `[0,τ]`. -/
theorem bd_first_exit {N k : ℕ} {P M : Finset (Fin N)} {x₀ e : Pos} {ℓ δ R Rh w C₁ κ c₀ τ : ℝ}
    {K : Pos → Pos} {Z : Config N} {γ : ℝ → Config N}
    (hK : ∀ x : Pos, ‖K x‖ ≤ 2 * (‖x‖ ^ 2)⁻¹)
    (hKc : 1 < k → ∀ x : Pos, ‖x‖ ≤ 3 / 4 * ℓ → ‖K x‖ ≤ (ℓ ^ 2)⁻¹)
    (hγ : ∀ t, HasDerivAt γ (CoulombCutoff.particleField K (γ t)) t) (hγ0 : γ 0 = Z)
    (hN1 : 1 ≤ N) (hP : P.card = k) (hM : M.card = k) (hdisj : Disjoint P M)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hℓRh : ℓ ≤ Rh) (hR : 0 < R) (hRRh : R ≤ Rh) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 16)
    (he : ‖e‖ = 1) (hC₁ : 0 ≤ C₁)
    (cs : ClusterStart P M x₀ e ℓ δ Z) (es : ExteriorStart ((P ∪ M)ᶜ) (N : ℝ) x₀ R Rh w C₁ Z)
    (hw : 0 ≤ w) (hκ : 0 < κ) (hκδ : κ ≤ δ / 8) (hκ2 : 32 * C₁ * κ ^ 2 ≤ δ / 8) (hc0 : c₀ ^ 2 ≤ δ / 8)
    (hκA : κ * (1 + 1027) ≤ 1 / 2)
    (hτ : 0 ≤ τ) (hτκ : τ ≤ κ * ℓ) (hτw : τ * w ≤ κ * R)
    (hτc : τ ^ 2 * (2 * (k : ℝ) / N) ≤ c₀ ^ 2 * ℓ ^ 3)
    (hτA : τ ^ 2 * ((N : ℝ) ^ (-(2 / 3 : ℝ)) / R ^ 2 + 2 * (k : ℝ) / N / Rh ^ 2) ≤ κ * R)
    (hH0 : ∀ i, (γ 0 i).1 = (Z i).1) (hγ0' : γ 0 = Z) :
    ∀ r ∈ Icc 0 τ, (∀ i ∈ P ∪ M, ‖(γ r i).1 - (Z i).1‖ ≤ δ * ℓ) ∧ (∀ i ∈ (P ∪ M)ᶜ, ‖(γ r i).1 - (Z i).1‖ ≤ R) := by
  classical
  set b : Fin N → ℝ := fun i => if i ∈ P ∪ M then δ * ℓ else R with hb
  have hbpos : ∀ i, 0 < b i := by
    intro i
    simp only [hb]
    split_ifs
    · exact mul_pos hδ0 hℓ
    · exact hR
  have hc : ∀ i, Continuous fun u => (γ u i).1 := fun i =>
    continuous_iff_continuousAt.2 fun u => (bd_label_deriv hγ i u).1.continuousAt
  have hdisp : ∀ i, Continuous fun u => ‖(γ u i).1 - (Z i).1‖ := fun i =>
    ((hc i).sub continuous_const).norm
  have hdisp0 : ∀ i, ‖(γ 0 i).1 - (Z i).1‖ = 0 := fun i => by rw [hH0 i, sub_self, norm_zero]
  -- the bad set and its closedness
  set B : Set ℝ := {u | u ∈ Icc 0 τ ∧ ∃ i, b i ≤ ‖(γ u i).1 - (Z i).1‖} with hB
  have hBeq : B = Icc 0 τ ∩ ⋃ i, {u | b i ≤ ‖(γ u i).1 - (Z i).1‖} := by
    ext u
    simp [hB, Set.mem_iUnion]
  have hBclosed : IsClosed B := by
    rw [hBeq]
    exact isClosed_Icc.inter (isClosed_iUnion_of_finite fun i => isClosed_le continuous_const (hdisp i))
  have hbdd : BddBelow B := ⟨0, fun u hu => hu.1.1⟩
  have hBempty : B = ∅ := by
    by_contra hne
    have hBne : B.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
    set s := sInf B with hs
    have hsB : s ∈ B := hBclosed.csInf_mem hBne hbdd
    have hs0 : 0 ≤ s := hsB.1.1
    have hsτ : s ≤ τ := hsB.1.2
    obtain ⟨i, hi⟩ := hsB.2
    -- strict bounds before `s`
    have hstrict : ∀ r, 0 ≤ r → r < s → ∀ j, ‖(γ r j).1 - (Z j).1‖ < b j := by
      intro r hr0 hrs j
      by_contra hcon
      push Not at hcon
      have hrB : r ∈ B := ⟨⟨hr0, by linarith⟩, j, hcon⟩
      have := csInf_le hbdd hrB
      linarith
    -- the half bounds before `s`
    have hhalf : ∀ r, 0 ≤ r → r < s → ∀ j, ‖(γ r j).1 - (Z j).1‖ ≤ b j / 2 := by
      intro r hr0 hrs j
      have hrs' : r ≤ s := hrs.le
      have hH : ∀ q ∈ Icc 0 r, (∀ l ∈ P ∪ M, ‖(γ q l).1 - (Z l).1‖ ≤ δ * ℓ) ∧
          (∀ l ∈ (P ∪ M)ᶜ, ‖(γ q l).1 - (Z l).1‖ ≤ R) := by
        intro q hq
        have hst := hstrict q hq.1 (lt_of_le_of_lt hq.2 hrs)
        refine ⟨fun l hl => ?_, fun l hl => ?_⟩
        · have h := hst l
          have hbl : b l = δ * ℓ := by simp only [hb, if_pos hl]
          rw [hbl] at h
          exact h.le
        · have h := hst l
          have hbl : b l = R := by simp only [hb, if_neg (Finset.mem_compl.mp hl)]
          rw [hbl] at h
          exact h.le
      have hu := bd_key hK hKc hγ hγ0' hN1 hP hM hdisj hℓ hℓ1 hℓRh hR hRRh hδ0 hδ he hC₁ cs es hw hκ hκδ hκ2 hc0 hκA
        hτ hr0 (le_trans hrs' hsτ) hτκ hτw hτc hτA hH
      by_cases hj : j ∈ P ∪ M
      · have hbl : b j = δ * ℓ := by simp only [hb, if_pos hj]
        rw [hbl]
        exact (hu r ⟨hr0, le_rfl⟩).1 j hj
      · have hbl : b j = R := by simp only [hb, if_neg hj]
        rw [hbl]
        exact (hu r ⟨hr0, le_rfl⟩).2 j (Finset.mem_compl.mpr hj)
    rcases eq_or_lt_of_le hs0 with h0 | hspos
    · rw [← h0, hdisp0] at hi
      linarith [hbpos i]
    · have hlim : Tendsto (fun r => ‖(γ r i).1 - (Z i).1‖) (𝓝[<] s) (𝓝 ‖(γ s i).1 - (Z i).1‖) :=
        ((hdisp i).tendsto s).mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ r in 𝓝[<] s, ‖(γ r i).1 - (Z i).1‖ ≤ b i / 2 := by
        filter_upwards [Ioo_mem_nhdsLT hspos] with r hr
        exact hhalf r hr.1.le hr.2 i
      have := le_of_tendsto hlim hev
      linarith [hbpos i]
  have hall : ∀ r ∈ Icc 0 τ, ∀ i, ‖(γ r i).1 - (Z i).1‖ < b i := by
    intro r hr i
    by_contra hcon
    push Not at hcon
    have hrB : r ∈ B := ⟨hr, i, hcon⟩
    rw [hBempty] at hrB
    exact hrB
  intro r hr
  refine ⟨fun l hl => ?_, fun l hl => ?_⟩
  · have h := hall r hr l
    have hbl : b l = δ * ℓ := by simp only [hb, if_pos hl]
    rw [hbl] at h
    exact h.le
  · have h := hall r hr l
    have hbl : b l = R := by simp only [hb, if_neg (Finset.mem_compl.mp hl)]
    rw [hbl] at h
    exact h.le

end ChaosF.BarrierProofs

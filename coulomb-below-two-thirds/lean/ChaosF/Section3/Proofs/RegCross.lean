module

public import ChaosF.Section3.Proofs.RegCrossAux
public import ChaosF.Section3.Proofs.RegPiece
public import ChaosF.Section3.Proofs.RegCrossSum

/-! # Part F, Section 3: the cross integrals of the regular partners (prefix `rx_`)

`rx_pair`: the impulse of one partner `j` of `i` over a window is at most `16π (charge/ε)/w₀ j`; `rx_I` and `rx_J`
sum over the partners with the dyadic classes of `rc_count`; `rx_cross` is the field `cross` of `RegularBounds`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}

/-- An integrand bounded by `F` and vanishing after `e` has its integral bounded by `∫_a^{min b e} F`. -/
lemma rx_restrict (g F : ℝ → ℝ) {a b e : ℝ} (hab : a ≤ b) (hae : a ≤ e)
    (hg : IntervalIntegrable g volume a b) (hF : IntervalIntegrable F volume a b)
    (hgF : ∀ u, g u ≤ F u) (hz : ∀ u ∈ Icc e b, g u = 0) :
    ∫ u in a..b, g u ≤ ∫ u in a..min b e, F u := by
  have haT : a ≤ min b e := le_min hab hae
  have hTb : min b e ≤ b := min_le_left _ _
  have hsub1 : uIcc a (min b e) ⊆ uIcc a b := by
    rw [uIcc_of_le haT, uIcc_of_le hab]; exact Icc_subset_Icc le_rfl hTb
  have hsub2 : uIcc (min b e) b ⊆ uIcc a b := by
    rw [uIcc_of_le hTb, uIcc_of_le hab]; exact Icc_subset_Icc haT le_rfl
  have hg1 : IntervalIntegrable g volume a (min b e) := hg.mono_set hsub1
  have hg2 : IntervalIntegrable g volume (min b e) b := hg.mono_set hsub2
  have hF1 : IntervalIntegrable F volume a (min b e) := hF.mono_set hsub1
  have hsplit : ∫ u in a..b, g u = (∫ u in a..min b e, g u) + ∫ u in min b e..b, g u :=
    (intervalIntegral.integral_add_adjacent_intervals hg1 hg2).symm
  have hzero : ∫ u in min b e..b, g u = 0 := by
    by_cases he : e ≤ b
    · rw [min_eq_right he]
      have hEq : EqOn g (fun _ => (0 : ℝ)) (uIcc e b) := fun u hu => by
        rw [uIcc_of_le he] at hu
        exact hz u hu
      rw [intervalIntegral.integral_congr hEq]
      simp
    · rw [min_eq_left (le_of_lt (not_le.1 he))]
      exact intervalIntegral.integral_same
  have hmono : ∫ u in a..min b e, g u ≤ ∫ u in a..min b e, F u :=
    intervalIntegral.integral_mono_on haT hg1 hF1 (fun u _ => hgF u)
  linarith

/-- The threshold of the pair velocity change, for the bound `rp_pair`. -/
lemma rx_pair_threshold (Cf : ℝ) : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    8 * sc eds n + 4 * max Cf 0 * sc eH n ≤ 1 / 100 * sc eUm n := by
  obtain ⟨N₀, h⟩ := rg_pair_gen_small (le_max_right Cf 0)
  exact ⟨N₀, h⟩

/-- **One partner** (`rx_pair`): the impulse of the partner `j` of `i` over a window ending before `entry i`, is at most
`16π (charge/ε)/w₀`, where `w₀ = ‖(γ 0 i).2 − (γ 0 j).2‖ ≥ sc eUm N`. -/
lemma rx_pair {Cf cf : ℝ} (hC : ChaosData T pad Cf cf f) {n : ℕ} (hn : 2 ≤ n)
    (hsm : 8 * sc eds n + 4 * max Cf 0 * sc eH n ≤ 1 / 100 * sc eUm n)
    (D : Block n) (H : Entries n) (hH : H.IsHistory D) (hD : D.Physical T pad f) (hpad : D.tf < pad)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ D.tf) (i j : Fin n) (hi : t₂ ≤ H.entry D i)
    (hw : sc eUm n ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖) :
    ∫ u in t₁..t₂, (if j ∈ H.partners D u i then D.F u i j else 0) ≤
      16 * Real.pi * (charge n / D.ε) / ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ := by
  have hn1 : 1 ≤ n := by omega
  have hsub : Icc t₁ t₂ ⊆ Icc 0 D.tf := fun x hx => ⟨ht₁.trans hx.1, hx.2.trans h2⟩
  have hcharge : 0 ≤ charge n := by unfold charge; positivity
  have hε : 0 < D.ε := block_eps_pos D hn
  have hch : 0 ≤ charge n / D.ε := div_nonneg hcharge hε.le
  have hw0 : 0 < ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ := lt_of_lt_of_le (rs_sc_pos _ n hn1) hw
  have hF0 : ∀ u, 0 ≤ D.F u i j := fun u => by
    show 0 ≤ Sparse.pairF D.ζ D.ε (D.γ u) i j
    unfold Sparse.pairF
    exact mul_nonneg hcharge (norm_nonneg _)
  have hFc : ContinuousOn (fun u => D.F u i j) (Icc 0 D.tf) := phys_F D hD hn i j
  have hIc : IntegrableOn (fun u => D.F u i j) (Icc t₁ t₂) :=
    (hFc.mono hsub).integrableOn_Icc
  have hFi : IntervalIntegrable (fun u => D.F u i j) volume t₁ t₂ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h12).2 hIc
  set g : ℝ → ℝ := fun u => if j ∈ H.partners D u i then D.F u i j else 0 with hg_def
  have hgF : ∀ u, g u ≤ D.F u i j := fun u => by
    simp only [hg_def]
    split_ifs
    · exact le_rfl
    · exact hF0 u
  have hgI : IntegrableOn g (Icc t₁ t₂) := by
    have h1 := hIc.indicator (rx_partner_meas D hD hn H hH.range i j)
    refine h1.congr_fun (fun u hu => ?_) measurableSet_Icc
    have hu' : u ∈ Icc 0 D.tf := hsub hu
    by_cases hp : j ∈ H.partners D u i
    · simp [hg_def, Set.indicator_apply, hp, hu']
    · simp [hg_def, Set.indicator_apply, hp]
  have hgi : IntervalIntegrable g volume t₁ t₂ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h12).2 hgI
  have hzero : ∀ u ∈ Icc (H.entry D j) t₂, g u = 0 := by
    intro u hu
    have hu' : u ≤ D.tf := hu.2.trans h2
    simp only [hg_def]
    rw [if_neg]
    intro hp
    have hlt := ((rg_notmem_cur_iff D H j hu').1 ((rx_mem_partners D H).1 hp).1).2
    exact absurd hu.1 (not_le.2 hlt)
  by_cases hE : t₁ ≤ H.entry D j
  · have hr := rx_restrict g (fun u => D.F u i j) h12 hE hgi hFi hgF hzero
    refine hr.trans ?_
    refine (rs_integral_F hn1 D hD i j hw0 ht₁ (le_min h12 hE) ((min_le_left _ _).trans h2) rfl ?_).trans le_rfl
    intro u hu
    have hu_tf : u ∈ Icc 0 D.tf := ⟨ht₁.trans hu.1, hu.2.trans ((min_le_left _ _).trans h2)⟩
    have hui : u ≤ H.entry D i := hu.2.trans ((min_le_left _ _).trans hi)
    have huj : u ≤ H.entry D j := hu.2.trans (min_le_right _ _)
    have hp := rp_pair hC hn1 hsm D H hH hD hpad hu_tf i j hui huj
    linarith [hw, hw0]
  · have hEq : EqOn g (fun _ => (0 : ℝ)) (uIcc t₁ t₂) := fun u hu => by
      rw [uIcc_of_le h12] at hu
      exact hzero u ⟨(not_le.1 hE).le.trans hu.1, hu.2⟩
    rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_zero]
    exact div_nonneg (mul_nonneg (by positivity) hch) hw0.le

end ChaosF.Proofs

module

public import ChaosF.Section7.Proofs.HatErrD3
public import ChaosF.Section7.Proofs.ErrLeDvv
public import ChaosF.Section4.Proofs.PointwisePairCosts
public import ChaosF.Section4.Proofs.MissContinuous
public import ChaosF.Section4.Proofs.RatioDwell
public import ChaosF.Section4.Proofs.PointwiseDev
public import ChaosF.Section4.Proofs.SquareExteriorSecant
public import ChaosF.Section6.Proofs.PairCapKernel
public import ChaosF.Section7.Proofs.HatErrA

/-! # hat_error (B) pieces: the pair `i l` of the list against the reference (see hatbrief, job H4) -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical

namespace S7

open S6
open ChaosF.Proofs

/-- The secant part of (B): the change of the exterior force between the physical and the reference pair. -/
theorem hte_sec_bound {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (χ : ℝ → ℝ) {pad Cf cf : ℝ}
    (hE : F.E.Good pad Cf cf) (hsol : F.E.Solution Z) (hI : L.I.InTime F.E.T) (hh : 0 < L.I.h)
    (hrr : 0 < rr L) (hε : 0 < F.E.ε N) (hr : F.E.ε N ≤ rr L / 16) (C : ℝ) (hC : 0 ≤ C)
    (hsec : ∀ x y : Pos, ‖outForce χ F.E.ζ (F.E.ε N) (rr L) x - outForce χ F.E.ζ (F.E.ε N) (rr L) y‖ ≤
      C * ‖x - y‖ * ((max (rr L) ‖x‖ ^ 3)⁻¹ + (max (rr L) ‖y‖ ^ 3)⁻¹))
    (hχ : RadialCutoff χ) (i l : Fin N) (back : Bool)
    (hrel : ∀ u ∈ Icc L.I.a L.I.b, ‖((Z u i).1 - (Z u l).1) -
        ((L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1)‖ ≤
      max (F.E.ε N) ‖(L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1‖ / 2) :
    ∫ u in L.I.a..L.I.b, charge N * ‖outForce χ F.E.ζ (F.E.ε N) (rr L) ((Z u i).1 - (Z u l).1) -
        outForce χ F.E.ζ (F.E.ε N) (rr L) ((L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1)‖ ≤
      9 * C * L.I.h ^ 2 * (dvv F L Z i + dvv F L Z l) *
        L.I.Bker F.E back (rr L) (Z (L.I.from' back) i) (Z (L.I.from' back) l) := by
  have hab := hI.order
  have ha := hI.start
  have hb := hI.stop
  have hp := hE.data.pad_pos
  have hwin : ∀ u ∈ Icc L.I.a L.I.b, u ∈ paddedWindow F.E.T pad := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hdv := step_dvv_ge F L Z pad Cf cf hE hsol ha hab hb
  have hpos (k : Fin N) (b' : Bool) (u : ℝ) (hu : u ∈ Icc L.I.a L.I.b) :
      ‖(Z u k).1 - (L.I.ref F.E Z b' u k).1‖ ≤ L.I.h * dvv F L Z k := by
    have e : (Z u k).1 - (L.I.ref F.E Z b' u k).1 = L.I.h • (L.I.dev F.E Z b' u k).1 := by
      unfold Step.dev
      rw [smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left ((norm_fst_le _).trans (hdv k b' u hu)) hh.le
  set δ := L.I.h * (dvv F L Z i + dvv F L Z l) with hδ
  have hδ0 : 0 ≤ δ := mul_nonneg hh.le (add_nonneg (hte_dvv_nonneg F L Z i) (hte_dvv_nonneg F L Z l))
  -- the difference of the two relative displacements is small
  have hdiff (u : ℝ) (hu : u ∈ Icc L.I.a L.I.b) :
      ‖((Z u i).1 - (Z u l).1) - ((L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1)‖ ≤ δ := by
    have e : ((Z u i).1 - (Z u l).1) - ((L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1) =
        ((Z u i).1 - (L.I.ref F.E Z back u i).1) - ((Z u l).1 - (L.I.ref F.E Z back u l).1) := by abel
    rw [e]
    have := norm_sub_le ((Z u i).1 - (L.I.ref F.E Z back u i).1) ((Z u l).1 - (L.I.ref F.E Z back u l).1)
    have h1 := hpos i back u hu
    have h2 := hpos l back u hu
    rw [hδ]
    linarith
  -- pointwise: the secant bound with comparable denominators
  have hpt (u : ℝ) (hu : u ∈ Icc L.I.a L.I.b) :
      ‖outForce χ F.E.ζ (F.E.ε N) (rr L) ((Z u i).1 - (Z u l).1) -
        outForce χ F.E.ζ (F.E.ε N) (rr L) ((L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1)‖ ≤
      9 * C * δ * (max (rr L) ‖(L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1‖ ^ 3)⁻¹ := by
    set x := (Z u i).1 - (Z u l).1 with hx
    set y := (L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1 with hy
    have hxy := hdiff u hu
    have hcmp : max (rr L) ‖y‖ / 2 ≤ max (rr L) ‖x‖ := by
      rcases le_total ‖y‖ (rr L) with h1 | h1
      · rw [max_eq_left h1]
        have := le_max_left (rr L) ‖x‖
        linarith
      · rw [max_eq_right h1]
        have hεy : F.E.ε N ≤ ‖y‖ := by linarith
        have hm : max (F.E.ε N) ‖y‖ = ‖y‖ := max_eq_right hεy
        have hr' : ‖x - y‖ ≤ ‖y‖ / 2 := by
          have := hrel u hu
          rw [← hm]
          exact this
        have hn : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by
          have := norm_sub_norm_le y x
          rwa [norm_sub_rev y x] at this
        have := le_max_right (rr L) ‖x‖
        linarith
    have hM : 0 < max (rr L) ‖y‖ := lt_of_lt_of_le hrr (le_max_left _ _)
    have hA : (max (rr L) ‖x‖ ^ 3)⁻¹ ≤ 8 * (max (rr L) ‖y‖ ^ 3)⁻¹ := by
      have key : ((max (rr L) ‖y‖ / 2) ^ 3)⁻¹ = 8 * (max (rr L) ‖y‖ ^ 3)⁻¹ := by
        rw [div_pow, inv_div]
        ring
      rw [← key]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hcmp 3)
    have hsx := hsec x y
    have hC' : C * ‖x - y‖ ≤ C * δ := mul_le_mul_of_nonneg_left hxy hC
    calc _ ≤ C * ‖x - y‖ * ((max (rr L) ‖x‖ ^ 3)⁻¹ + (max (rr L) ‖y‖ ^ 3)⁻¹) := hsx
      _ ≤ C * δ * ((max (rr L) ‖x‖ ^ 3)⁻¹ + (max (rr L) ‖y‖ ^ 3)⁻¹) :=
          mul_le_mul_of_nonneg_right hC' (by positivity)
      _ ≤ C * δ * (8 * (max (rr L) ‖y‖ ^ 3)⁻¹ + (max (rr L) ‖y‖ ^ 3)⁻¹) :=
          mul_le_mul_of_nonneg_left (add_le_add hA le_rfl) (mul_nonneg hC hδ0)
      _ = 9 * C * δ * (max (rr L) ‖y‖ ^ 3)⁻¹ := by ring
  have hΔc : ContinuousOn (fun u => (L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1) (Icc L.I.a L.I.b) :=
    ((pointwise_mark_cont hE L.I hI Z hsol back i).2.fst).sub
      ((pointwise_mark_cont hE L.I hI Z hsol back l).2.fst)
  have hXc : ContinuousOn (fun u => (Z u i).1 - (Z u l).1) (Icc L.I.a L.I.b) :=
    ((pointwise_mark_cont hE L.I hI Z hsol back i).1.fst).sub
      ((pointwise_mark_cont hE L.I hI Z hsol back l).1.fst)
  have hBc : ContinuousOn (fun u => (max (rr L) ‖(L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1‖ ^ 3)⁻¹)
      (Icc L.I.a L.I.b) := by
    refine ContinuousOn.inv₀ (ContinuousOn.pow (continuousOn_const.sup hΔc.norm) 3) fun u _ => ?_
    exact pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le hrr (le_max_left _ _)))
  have hLc : ContinuousOn (fun u => charge N * ‖outForce χ F.E.ζ (F.E.ε N) (rr L) ((Z u i).1 - (Z u l).1) -
      outForce χ F.E.ζ (F.E.ε N) (rr L) ((L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1)‖)
      (Icc L.I.a L.I.b) := by
    have c1 := (miss_out_cont χ F.E.ζ hχ hE.cut (F.E.ε N) (rr L) hε hrr).comp_continuousOn hXc
    have c2 := (miss_out_cont χ F.E.ζ hχ hE.cut (F.E.ε N) (rr L) hε hrr).comp_continuousOn hΔc
    exact continuousOn_const.mul (c1.sub c2).norm
  have hBk : L.I.Bker F.E back (rr L) (Z (L.I.from' back) i) (Z (L.I.from' back) l) =
      charge N / L.I.h * ∫ u in L.I.a..L.I.b, (max (rr L) ‖(L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1‖ ^ 3)⁻¹ :=
    rfl
  rw [hBk]
  calc _ ≤ ∫ u in L.I.a..L.I.b, (charge N * (9 * C * δ)) *
        (max (rr L) ‖(L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1‖ ^ 3)⁻¹ :=
        intervalIntegral.integral_mono_on hab (hLc.intervalIntegrable_of_Icc hab)
          ((hBc.const_mul _).intervalIntegrable_of_Icc hab) fun u hu => by
          have := mul_le_mul_of_nonneg_left (hpt u hu) (hte_charge_nonneg N)
          linarith [this]
    _ = charge N * (9 * C * δ) * ∫ u in L.I.a..L.I.b, (max (rr L) ‖(L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1‖ ^ 3)⁻¹ :=
        intervalIntegral.integral_const_mul _ _
    _ = _ := by
        rw [hδ]
        field_simp



/-- The cut-off part of the inner force is at most the bare kernel, and is bounded by `8/ max(ε,|y|)²` when `|x|` is small. -/
theorem hte_cut_near {ζ : ℝ → ℝ} (hζ : Cutoff ζ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (ε r : ℝ) (x y : Pos)
    (hε : 0 < ε) (hrel : ‖x - y‖ ≤ max ε ‖y‖ / 2) (hlt : ‖x‖ < r / 2) :
    ‖coreForce ζ ε x - outForce χ ζ ε r x‖ ≤ 8 / (max ε ‖y‖) ^ 2 := by
  have e : coreForce ζ ε x - outForce χ ζ ε r x = χ (‖x‖ / (r / 4)) • coreForce ζ ε x := by
    unfold outForce radialForce
    abel
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ.range _).1]
  have hχ1 : χ (‖x‖ / (r / 4)) ≤ 1 := (hχ.range _).2
  have hc : ‖coreForce ζ ε x‖ ≤ 2 / (max ε ‖x‖) ^ 2 := ChaosF.Proofs.cap_core_bound hζ hε x
  have hm : max ε ‖y‖ / 2 ≤ max ε ‖x‖ := by
    rcases le_total ‖y‖ ε with h1 | h1
    · rw [max_eq_left h1]
      linarith [le_max_left ε ‖x‖]
    · rw [max_eq_right h1] at hrel ⊢
      have hn : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by
        have := norm_sub_norm_le y x
        rwa [norm_sub_rev y x] at this
      have := le_max_right ε ‖x‖
      linarith
  have hpos : 0 < max ε ‖y‖ / 2 := by linarith [le_max_left ε ‖y‖]
  have h2 : (max ε ‖y‖ / 2) ^ 2 ≤ (max ε ‖x‖) ^ 2 := pow_le_pow_left₀ hpos.le hm 2
  have h3 : 2 / (max ε ‖x‖) ^ 2 ≤ 8 / (max ε ‖y‖) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : (max ε ‖y‖ / 2) ^ 2 * 4 = (max ε ‖y‖) ^ 2 := by ring
    linarith [h2, h4]
  calc _ ≤ 1 * ‖coreForce ζ ε x‖ := mul_le_mul_of_nonneg_right hχ1 (norm_nonneg _)
    _ ≤ 2 / (max ε ‖x‖) ^ 2 := by linarith [hc]
    _ ≤ 8 / (max ε ‖y‖) ^ 2 := h3

/-- (B) The pair `i l` of the list against the reference: the near part (bounded by `pb`, if the pair is near and the cut-off is active) and the secant part (bounded by `h² Bker (δ_i + δ_l)`). -/
theorem hte_pair_in (pad Cf cf : ℝ) (hCf : 0 < Cf) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) :
    ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, ∀ {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (S₀ : Finset (Fin N))
      (back : Bool) (i l : Fin N),
      N₀ ≤ N → 2 ≤ N → F.E.Good pad Cf cf → F.E.Solution Z → L.I.InTime F.E.T → 0 < L.I.h →
      L.I.b - L.I.a ≤ L.I.h → L.I.Scales → 0 < F.E.ε N → F.E.ε N ≤ rr L / 16 → 0 < rr L →
      rr L ≤ dPlus L.I.h N → i ∈ S₀ → l ∈ S₀ → i ≠ l →
      ‖(Z (L.I.from' back) i).2‖ ≤ logScale N ^ 2 → ‖(Z (L.I.from' back) l).2‖ ≤ logScale N ^ 2 →
      (∀ u ∈ Icc L.I.a L.I.b, ‖((Z u i).1 - (Z u l).1) -
        ((L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1)‖ ≤
          max (F.E.ε N) ‖(L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1‖ / 2) →
      ∀ Lm : ℝ, 2 ≤ Lm →
      ∫ u in L.I.a..L.I.b, charge N * ‖F.E.K N ((Z u i).1 - (Z u l).1) -
          outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel (L.I.from' back) (Z (L.I.from' back)) i l u).1‖ ≤
        K * ((if L.I.pr F.E back (Z (L.I.from' back) i) (Z (L.I.from' back) l) ≤ Lm * rr L then
            bn F L back (Z (L.I.from' back)) S₀ i l else 0) +
          L.I.h ^ 2 * (L.I.Bker F.E back (rr L) (Z (L.I.from' back) i) (Z (L.I.from' back) l) *
            (dvv F L Z i + dvv F L Z l))) := by
  obtain ⟨C, hC, hsec0⟩ := square_exterior_secant χ hχ
  obtain ⟨N₀, hdw⟩ := ratio_pair_dwell pad Cf cf hCf
  refine ⟨max 128 (9 * C), lt_of_lt_of_le (by norm_num) (le_max_left _ _), N₀, ?_⟩
  intro N F L Z S₀ back i l hN₀ hN2 hE hsol hI hh hlen hs hε hεr hrr hr1 hi hl hil hsi hsl hrel Lm hLm
  have hab := hI.order
  have hK128 : (128 : ℝ) ≤ max 128 (9 * C) := le_max_left _ _
  have hK9 : 9 * C ≤ max 128 (9 * C) := le_max_right _ _
  have hK0 : 0 ≤ max 128 (9 * C) := le_trans (by norm_num) hK128
  have hsec : ∀ x y : Pos, ‖outForce χ F.E.ζ (F.E.ε N) (rr L) x - outForce χ F.E.ζ (F.E.ε N) (rr L) y‖ ≤
      C * ‖x - y‖ * ((max (rr L) ‖x‖ ^ 3)⁻¹ + (max (rr L) ‖y‖ ^ 3)⁻¹) :=
    fun x y => hsec0 F.E.ζ hE.cut (F.E.ε N) (rr L) hε hrr hεr x y
  have h2 := hte_sec_bound F L Z χ hE hsol hI hh hrr hε hεr C hC.le hsec hχ i l back hrel
  have hΔc : ContinuousOn (fun u => (L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1) (Icc L.I.a L.I.b) :=
    ((pointwise_mark_cont hE L.I hI Z hsol back i).2.fst).sub ((pointwise_mark_cont hE L.I hI Z hsol back l).2.fst)
  have hXc : ContinuousOn (fun u => (Z u i).1 - (Z u l).1) (Icc L.I.a L.I.b) :=
    ((pointwise_mark_cont hE L.I hI Z hsol back i).1.fst).sub ((pointwise_mark_cont hE L.I hI Z hsol back l).1.fst)
  have hOΔx : ContinuousOn (fun u => outForce χ F.E.ζ (F.E.ε N) (rr L) ((L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1))
      (Icc L.I.a L.I.b) := (miss_out_cont χ F.E.ζ hχ hE.cut (F.E.ε N) (rr L) hε hrr).comp_continuousOn hΔc
  have hOΔX : ContinuousOn (fun u => outForce χ F.E.ζ (F.E.ε N) (rr L) ((Z u i).1 - (Z u l).1)) (Icc L.I.a L.I.b) :=
    (miss_out_cont χ F.E.ζ hχ hE.cut (F.E.ε N) (rr L) hε hrr).comp_continuousOn hXc
  have hfc : ContinuousOn (fun u => charge N * ‖F.E.K N ((Z u i).1 - (Z u l).1) -
      outForce χ F.E.ζ (F.E.ε N) (rr L) ((L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1)‖) (Icc L.I.a L.I.b) :=
    continuousOn_const.mul ((((pointwise_pair_cont hE hN2 L.I hI Z hsol back i l).1).sub hOΔx).norm)
  have hg2 : ContinuousOn (fun u => charge N * ‖outForce χ F.E.ζ (F.E.ε N) (rr L) ((Z u i).1 - (Z u l).1) -
      outForce χ F.E.ζ (F.E.ε N) (rr L) ((L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1)‖) (Icc L.I.a L.I.b) :=
    continuousOn_const.mul ((hOΔX.sub hOΔx).norm)
  have hdwell : (∫ u in L.I.a..L.I.b, charge N / (max (F.E.ε N) ‖(L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1‖) ^ 2)
      ≤ 16 * L.I.pb F.E back (Z (L.I.from' back) i) (Z (L.I.from' back) l) := by
    have := (hdw N hN₀ hN2 L.I hs F.E hE hI back (Z (L.I.from' back) i) (Z (L.I.from' back) l) hsi hsl).1
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    exact this
  have hρc : ContinuousOn (fun u => charge N / (max (F.E.ε N) ‖(L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1‖) ^ 2)
      (Icc L.I.a L.I.b) :=
    ContinuousOn.div continuousOn_const (ContinuousOn.pow (continuousOn_const.sup hΔc.norm) 2)
      fun u _ => pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le hε (le_max_left _ _)))
  have hpb : 0 ≤ L.I.pb F.E back (Z (L.I.from' back) i) (Z (L.I.from' back) l) := hte_pb_nonneg F L back _ _
  have hBk : 0 ≤ L.I.Bker F.E back (rr L) (Z (L.I.from' back) i) (Z (L.I.from' back) l) :=
    hte_Bker_nonneg F L back (rr L) _ _ hh.le hab
  have hSg : 0 ≤ dvv F L Z i + dvv F L Z l := add_nonneg (hte_dvv_nonneg F L Z i) (hte_dvv_nonneg F L Z l)
  by_cases hact : ∃ u ∈ Icc L.I.a L.I.b, ‖(Z u i).1 - (Z u l).1‖ < rr L / 2
  · obtain ⟨u0, hu0, hlt0⟩ := hact
    have hm0 : max (F.E.ε N) ‖(L.I.ref F.E Z back u0 i).1 - (L.I.ref F.E Z back u0 l).1‖ ≤ rr L := by
      rcases le_total ‖(L.I.ref F.E Z back u0 i).1 - (L.I.ref F.E Z back u0 l).1‖ (F.E.ε N) with h1 | h1
      · rw [max_eq_left h1]
        linarith
      · rw [max_eq_right h1]
        have h3 := hrel u0 hu0
        rw [max_eq_right h1] at h3
        have h4 := norm_sub_le ((Z u0 i).1 - (Z u0 l).1)
          (((Z u0 i).1 - (Z u0 l).1) - ((L.I.ref F.E Z back u0 i).1 - (L.I.ref F.E Z back u0 l).1))
        rw [sub_sub_cancel] at h4
        linarith
    have hbdd : BddBelow ((fun u => max (F.E.ε N) ‖(L.I.path F.E back u (Z (L.I.from' back) i)).1 -
        (L.I.path F.E back u (Z (L.I.from' back) l)).1‖) '' Icc L.I.a L.I.b) :=
      ⟨0, by rintro _ ⟨v, _, rfl⟩; exact le_trans hε.le (le_max_left _ _)⟩
    have hpr : L.I.pr F.E back (Z (L.I.from' back) i) (Z (L.I.from' back) l) ≤ rr L := by
      unfold Step.pr
      exact (csInf_le hbdd ⟨u0, hu0, rfl⟩).trans hm0
    have hif : (if L.I.pr F.E back (Z (L.I.from' back) i) (Z (L.I.from' back) l) ≤ Lm * rr L then
        bn F L back (Z (L.I.from' back)) S₀ i l else 0) = L.I.pb F.E back (Z (L.I.from' back) i) (Z (L.I.from' back) l) := by
      have hLr : rr L ≤ Lm * rr L := by nlinarith
      rw [if_pos (hpr.trans hLr)]
      unfold bn Ne
      rw [if_pos ⟨hi, hl, hil, hpr.trans hr1⟩]
    rw [hif]
    have hpt : ∀ u ∈ Icc L.I.a L.I.b, charge N * ‖F.E.K N ((Z u i).1 - (Z u l).1) -
        outForce χ F.E.ζ (F.E.ε N) (rr L) ((L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1)‖ ≤
        8 * (charge N / (max (F.E.ε N) ‖(L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1‖) ^ 2) +
          charge N * ‖outForce χ F.E.ζ (F.E.ε N) (rr L) ((Z u i).1 - (Z u l).1) -
            outForce χ F.E.ζ (F.E.ε N) (rr L) ((L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1)‖ := by
      intro u hu
      have hA : ‖F.E.K N ((Z u i).1 - (Z u l).1) - outForce χ F.E.ζ (F.E.ε N) (rr L) ((Z u i).1 - (Z u l).1)‖ ≤
          8 / (max (F.E.ε N) ‖(L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1‖) ^ 2 := by
        by_cases hx : ‖(Z u i).1 - (Z u l).1‖ < rr L / 2
        · exact hte_cut_near hE.cut χ hχ (F.E.ε N) (rr L) _ _ hε (hrel u hu) hx
        · have hx' : rr L / 2 ≤ ‖(Z u i).1 - (Z u l).1‖ := not_lt.mp hx
          rw [show F.E.K N ((Z u i).1 - (Z u l).1) = coreForce F.E.ζ (F.E.ε N) ((Z u i).1 - (Z u l).1) from rfl,
            hte_out_far χ hχ F.E.ζ (F.E.ε N) (rr L) hrr _ hx', sub_self, norm_zero]
          positivity
      have hsplit : F.E.K N ((Z u i).1 - (Z u l).1) -
          outForce χ F.E.ζ (F.E.ε N) (rr L) ((L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1) =
          (F.E.K N ((Z u i).1 - (Z u l).1) - outForce χ F.E.ζ (F.E.ε N) (rr L) ((Z u i).1 - (Z u l).1)) +
          (outForce χ F.E.ζ (F.E.ε N) (rr L) ((Z u i).1 - (Z u l).1) -
            outForce χ F.E.ζ (F.E.ε N) (rr L) ((L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1)) := by
        abel
      have htri := norm_add_le (F.E.K N ((Z u i).1 - (Z u l).1) - outForce χ F.E.ζ (F.E.ε N) (rr L) ((Z u i).1 - (Z u l).1))
        (outForce χ F.E.ζ (F.E.ε N) (rr L) ((Z u i).1 - (Z u l).1) -
          outForce χ F.E.ζ (F.E.ε N) (rr L) ((L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1))
      rw [← hsplit] at htri
      have hq := mul_le_mul_of_nonneg_left (htri.trans (add_le_add hA le_rfl)) (hte_charge_nonneg N)
      exact hq.trans_eq (by ring)
    have hg1 : ContinuousOn (fun u => 8 * (charge N / (max (F.E.ε N) ‖(L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1‖) ^ 2))
        (Icc L.I.a L.I.b) := continuousOn_const.mul hρc
    have hI1 := hg1.intervalIntegrable_of_Icc (μ := volume) hab
    have hI2 := hg2.intervalIntegrable_of_Icc (μ := volume) hab
    have hint := intervalIntegral.integral_mono_on hab (hfc.intervalIntegrable_of_Icc (μ := volume) hab)
      (hI1.add hI2) hpt
    rw [intervalIntegral.integral_add hI1 hI2, intervalIntegral.integral_const_mul (8 : ℝ)] at hint
    have hfin1 : 8 * (∫ u in L.I.a..L.I.b, charge N / (max (F.E.ε N) ‖(L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1‖) ^ 2)
        ≤ 8 * (16 * L.I.pb F.E back (Z (L.I.from' back) i) (Z (L.I.from' back) l)) :=
      mul_le_mul_of_nonneg_left hdwell (by norm_num)
    have hX : 0 ≤ L.I.h ^ 2 * (L.I.Bker F.E back (rr L) (Z (L.I.from' back) i) (Z (L.I.from' back) l) *
        (dvv F L Z i + dvv F L Z l)) := mul_nonneg (sq_nonneg _) (mul_nonneg hBk hSg)
    have hK1 : 128 * L.I.pb F.E back (Z (L.I.from' back) i) (Z (L.I.from' back) l) ≤
        max 128 (9 * C) * L.I.pb F.E back (Z (L.I.from' back) i) (Z (L.I.from' back) l) :=
      mul_le_mul_of_nonneg_right hK128 hpb
    have hK2 : 9 * C * (L.I.h ^ 2 * (L.I.Bker F.E back (rr L) (Z (L.I.from' back) i) (Z (L.I.from' back) l) *
        (dvv F L Z i + dvv F L Z l))) ≤ max 128 (9 * C) * (L.I.h ^ 2 * (L.I.Bker F.E back (rr L) (Z (L.I.from' back) i)
        (Z (L.I.from' back) l) * (dvv F L Z i + dvv F L Z l))) := mul_le_mul_of_nonneg_right hK9 hX
    calc _ ≤ 8 * (∫ u in L.I.a..L.I.b, charge N / (max (F.E.ε N) ‖(L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1‖) ^ 2) +
          ∫ u in L.I.a..L.I.b, charge N * ‖outForce χ F.E.ζ (F.E.ε N) (rr L) ((Z u i).1 - (Z u l).1) -
            outForce χ F.E.ζ (F.E.ε N) (rr L) ((L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1)‖ := hint
      _ ≤ 8 * (16 * L.I.pb F.E back (Z (L.I.from' back) i) (Z (L.I.from' back) l)) +
          9 * C * L.I.h ^ 2 * (dvv F L Z i + dvv F L Z l) *
            L.I.Bker F.E back (rr L) (Z (L.I.from' back) i) (Z (L.I.from' back) l) := add_le_add hfin1 h2
      _ = 128 * L.I.pb F.E back (Z (L.I.from' back) i) (Z (L.I.from' back) l) + 9 * C * (L.I.h ^ 2 * (L.I.Bker F.E back (rr L) (Z (L.I.from' back) i) (Z (L.I.from' back) l) * (dvv F L Z i + dvv F L Z l))) := by ring
      _ ≤ max 128 (9 * C) * L.I.pb F.E back (Z (L.I.from' back) i) (Z (L.I.from' back) l) +
          max 128 (9 * C) * (L.I.h ^ 2 * (L.I.Bker F.E back (rr L) (Z (L.I.from' back) i) (Z (L.I.from' back) l) * (dvv F L Z i + dvv F L Z l))) :=
          add_le_add hK1 hK2
      _ = _ := by ring
  · push_neg at hact
    have hpt : ∀ u ∈ Icc L.I.a L.I.b, charge N * ‖F.E.K N ((Z u i).1 - (Z u l).1) -
        outForce χ F.E.ζ (F.E.ε N) (rr L) ((L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1)‖ ≤
        charge N * ‖outForce χ F.E.ζ (F.E.ε N) (rr L) ((Z u i).1 - (Z u l).1) -
          outForce χ F.E.ζ (F.E.ε N) (rr L) ((L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1)‖ := by
      intro u hu
      have e : F.E.K N ((Z u i).1 - (Z u l).1) = outForce χ F.E.ζ (F.E.ε N) (rr L) ((Z u i).1 - (Z u l).1) := by
        rw [hte_out_far χ hχ F.E.ζ (F.E.ε N) (rr L) hrr _ (hact u hu)]
        rfl
      rw [e]
    have hint := intervalIntegral.integral_mono_on hab (hfc.intervalIntegrable_of_Icc (μ := volume) hab)
      (hg2.intervalIntegrable_of_Icc (μ := volume) hab) hpt
    have hnn : 0 ≤ (if L.I.pr F.E back (Z (L.I.from' back) i) (Z (L.I.from' back) l) ≤ Lm * rr L then
        bn F L back (Z (L.I.from' back)) S₀ i l else 0) := by
      split_ifs
      · exact hte_bn_nonneg F L back _ S₀ i l
      · exact le_rfl
    have hX : 0 ≤ L.I.h ^ 2 * (L.I.Bker F.E back (rr L) (Z (L.I.from' back) i) (Z (L.I.from' back) l) *
        (dvv F L Z i + dvv F L Z l)) := mul_nonneg (sq_nonneg _) (mul_nonneg hBk hSg)
    have hK2 : 9 * C * (L.I.h ^ 2 * (L.I.Bker F.E back (rr L) (Z (L.I.from' back) i) (Z (L.I.from' back) l) *
        (dvv F L Z i + dvv F L Z l))) ≤ max 128 (9 * C) * (L.I.h ^ 2 * (L.I.Bker F.E back (rr L) (Z (L.I.from' back) i)
        (Z (L.I.from' back) l) * (dvv F L Z i + dvv F L Z l))) := mul_le_mul_of_nonneg_right hK9 hX
    have hK3 := mul_nonneg hK0 hnn
    calc _ ≤ _ := hint
      _ ≤ 9 * C * L.I.h ^ 2 * (dvv F L Z i + dvv F L Z l) *
            L.I.Bker F.E back (rr L) (Z (L.I.from' back) i) (Z (L.I.from' back) l) := h2
      _ = 9 * C * (L.I.h ^ 2 * (L.I.Bker F.E back (rr L) (Z (L.I.from' back) i) (Z (L.I.from' back) l) *
            (dvv F L Z i + dvv F L Z l))) := by ring
      _ ≤ _ := by rw [mul_add]; linarith

end S7

end ChaosF

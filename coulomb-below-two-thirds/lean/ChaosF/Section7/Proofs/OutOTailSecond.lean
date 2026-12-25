module

public import ChaosF.Section7.Proofs.ArrWeightedRowAll
public import ChaosF.Section7.Proofs.ArrWeightedIncrements
public import ChaosF.Section7.Proofs.TwoVisitSide
public import ChaosF.Section3.Proofs.SparseCells
public import ChaosF.Section4.Proofs.MissPath

/-! # Second moment of a centered exterior row with a bounded time weight -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set S7

private lemma out_o_tail_ui_le {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d q : ℝ} (hε : 0 < ε) (hd : 0 < d)
    {K : ℕ} (hK1 : 4 / d ≤ (2 : ℝ) ^ K) (hq : 0 ≤ q) {φ : ℝ → ℝ → Phase → Phase} {a c e : ℝ} {x : ℝ → Pos}
    (hce : c ≤ e) (hAm : Measurable (fun p : ℝ × Phase => arr_weighted_Ac K φ a c e x p.2 p.1))
    (hAM : ∀ (u : ℝ) (z' : Phase), arr_weighted_Ac K φ a c e x z' u ≤ ∑ k ∈ Finset.range K, (4 : ℝ) ^ (k + 1))
    (hA0 : ∀ (u : ℝ) (z' : Phase), 0 ≤ arr_weighted_Ac K φ a c e x z' u) (z' : Phase) :
    (∫ u in c..e, ‖q • outForce χ ζ ε d (x u - (φ u a z').1)‖) ≤ q * ((e - c) + ∫ u in Ioc c e, arr_weighted_Ac K φ a c e x z' u) := by
  have hpair : Measurable (fun u : ℝ => ((u, z') : ℝ × Phase)) := measurable_id.prodMk measurable_const
  have hgm : Measurable (fun u : ℝ => arr_weighted_Ac K φ a c e x z' u) := by
    have h := hAm.comp hpair
    exact h
  have hgint : IntervalIntegrable (fun u => q * (1 + arr_weighted_Ac K φ a c e x z' u)) volume c e := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hce]
    refine ic_intOn_Ioc ((measurable_const.add hgm).const_mul q) c e
      (q * (1 + ∑ k ∈ Finset.range K, (4 : ℝ) ^ (k + 1))) (fun u => ?_)
    show |q * (1 + arr_weighted_Ac K φ a c e x z' u)| ≤ q * (1 + ∑ k ∈ Finset.range K, (4 : ℝ) ^ (k + 1))
    have h0 := hA0 u z'
    have h1 := hAM u z'
    rw [abs_of_nonneg (mul_nonneg hq (by linarith))]
    exact mul_le_mul_of_nonneg_left (by linarith) hq
  have hbd : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ Ioc c e →
      ‖‖q • outForce χ ζ ε d (x u - (φ u a z').1)‖‖ ≤ q * (1 + arr_weighted_Ac K φ a c e x z' u) :=
    ae_of_all _ fun u hu => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact arr_weighted_row_dom hχ hζ hε hd hK1 hq hu
  have hA_int : IntervalIntegrable (fun t => arr_weighted_Ac K φ a c e x z' t) volume c e :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hce).2
      (ic_intOn_Ioc hgm c e (∑ k ∈ Finset.range K, (4 : ℝ) ^ (k + 1)) (fun t => by
        rw [abs_of_nonneg (hA0 t z')]
        exact hAM t z'))
  have hint := intervalIntegral.norm_integral_le_of_norm_le hce hbd hgint
  refine (le_abs_self _).trans (hint.trans (le_of_eq ?_))
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const hA_int,
    intervalIntegral.integral_const, intervalIntegral.integral_of_le hce, smul_eq_mul, mul_one]

private theorem out_o_tail_long {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ)
    {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {B u₀ : ℝ} (hB : 0 ≤ B)
    (H2 : ∀ a t s : ℝ, a ∈ paddedWindow T pad → t ∈ paddedWindow T pad →
      s ∈ paddedWindow T pad → 0 < s - t → s - t ≤ u₀ →
      ∀ X Y : Pos, ∀ r R : ℝ, 0 < r → 0 < R →
      RepulsiveChaos.markLaw f a {z | ‖X - (φ t a z).1‖ ≤ r ∧ ‖Y - (φ s a z).1‖ ≤ R} ≤
        ENNReal.ofReal (B * min (min (r ^ 3) (R ^ 3)) (r ^ 3 * R ^ 3 / (s - t) ^ 3))) :
    let C := 2 * (1 + 18432 * B)
    0 ≤ C ∧ ∀ {ε d q : ℝ}, 0 < ε → 0 < d → d ≤ 1 → 0 ≤ q →
      ∀ {a c e : ℝ}, a ∈ paddedWindow T pad → c ∈ paddedWindow T pad → e ∈ paddedWindow T pad →
      c < e → e - c ≤ u₀ → e - c ≤ 1 → d ≤ e - c → ∀ x : ℝ → Pos, Continuous x →
      ∫ z', (∫ u in c..e, ‖q • outForce χ ζ ε d (x u - (φ u a z').1)‖) ^ 2 ∂(RepulsiveChaos.markLaw f a) ≤
        C * q ^ 2 * (e - c) * (1 + |Real.log d|) ^ 3 := by
  refine ⟨by positivity, ?_⟩
  intro ε d q hε hd hd1 hq a c e ha hc he hce hl hl1 hdl x hx
  obtain ⟨K, hK1, hK2, hK3⟩ := ie_K_exists hd hd1
  have : IsProbabilityMeasure (RepulsiveChaos.markLaw f a) :=
    (RepulsiveChaos.markLaw_facts hf.toRepulsive a ha).1
  have : IsFiniteMeasure (volume.restrict (Ioc c e)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hce' : c ≤ e := hce.le
  have hAm : Measurable (fun p : ℝ × Phase => arr_weighted_Ac K φ a c e x p.2 p.1) :=
    arr_weighted_Ac_meas (K := K) hφ ha hc he hce' x hx
  have hAM : ∀ (u : ℝ) (z' : Phase), arr_weighted_Ac K φ a c e x z' u ≤ ∑ k ∈ Finset.range K, (4 : ℝ) ^ (k + 1) :=
    fun u z' => arr_weighted_Ac_le K φ a c e x z' u
  have hA0 : ∀ (u : ℝ) (z' : Phase), 0 ≤ arr_weighted_Ac K φ a c e x z' u :=
    fun u z' => arr_weighted_Ac_nonneg K φ a c e x z' u
  have hL0 : 0 < e - c := by linarith
  -- the Fubini step: `∫ Y² dμ ≤ ∫∫ Gb`
  have hGi := ic_Gb_int (c := c) (e := e) hd (k1 := 256 * B * (K : ℝ) ^ 2 / d) (k2 := 16 * B * (K : ℝ) ^ 2)
    (by positivity) (by positivity)
  have hYsq := iq_sq_fubini (RepulsiveChaos.markLaw f a) (Ioc c e) (fun u z' => arr_weighted_Ac K φ a c e x z' u)
    (fun u z' => hA0 u z') (fun u z' => hAM u z') hAm
    (fun p : ℝ × ℝ => (if |p.1 - p.2| < d then 256 * B * (K : ℝ) ^ 2 / d else 0) +
      16 * B * (K : ℝ) ^ 2 * (if d ≤ |p.1 - p.2| then |p.1 - p.2|⁻¹ else 0)) hGi
    (arr_weighted_G_ae hf hφ hB H2 ha hc he hd hK2 hl x)
  have hprod := ic_prod_bound (c := c) (e := e) hd hdl (k1 := 256 * B * (K : ℝ) ^ 2 / d)
    (k2 := 16 * B * (K : ℝ) ^ 2) (by positivity) (by positivity)
  have hlog : Real.log ((e - c) / d) ≤ |Real.log d| := by
    rw [Real.log_div hL0.ne' hd.ne']
    have h1 : Real.log (e - c) ≤ 0 := Real.log_nonpos hL0.le hl1
    have h2 : -Real.log d ≤ |Real.log d| := neg_le_abs _
    linarith
  have hS := (hprod.trans (iq_S_bound hB (Nat.cast_nonneg K) hd hL0 hlog))
  have hUI : ∫ z', (∫ u in c..e, ‖q • outForce χ ζ ε d (x u - (φ u a z').1)‖) ^ 2 ∂(RepulsiveChaos.markLaw f a) ≤
      ∫ z', (2 * q ^ 2 * (e - c) ^ 2 + 2 * q ^ 2 * (∫ u in Ioc c e, arr_weighted_Ac K φ a c e x z' u) ^ 2)
        ∂(RepulsiveChaos.markLaw f a) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun z' => by positivity)
      ((integrable_const _).add ((arr_weighted_Y_sq_int (μ := RepulsiveChaos.markLaw f a) hce' hAm hAM hA0).const_mul _))
      (ae_of_all _ fun z' => ?_)
    exact iq_sq_ineq (intervalIntegral.integral_nonneg hce' fun u _ => norm_nonneg _) (out_o_tail_ui_le hχ hζ hε hd hK1 hq hce' hAm hAM hA0 z')
  have hsplit : ∫ z', (2 * q ^ 2 * (e - c) ^ 2 + 2 * q ^ 2 * (∫ u in Ioc c e, arr_weighted_Ac K φ a c e x z' u) ^ 2)
      ∂(RepulsiveChaos.markLaw f a) =
      2 * q ^ 2 * (e - c) ^ 2 + 2 * q ^ 2 *
        ∫ z', (∫ u in Ioc c e, arr_weighted_Ac K φ a c e x z' u) ^ 2 ∂(RepulsiveChaos.markLaw f a) := by
    rw [integral_add (integrable_const _)
      ((arr_weighted_Y_sq_int (μ := RepulsiveChaos.markLaw f a) hce' hAm hAM hA0).const_mul _), integral_const,
      integral_const_mul]
    simp
  have key := iq_arith hB (Nat.cast_nonneg K) hK3 (abs_nonneg _) hL0 hl1 hq
    (S := ∫ z', (∫ u in Ioc c e, arr_weighted_Ac K φ a c e x z' u) ^ 2 ∂(RepulsiveChaos.markLaw f a))
    (hYsq.trans hS)
  calc ∫ z', (∫ u in c..e, ‖q • outForce χ ζ ε d (x u - (φ u a z').1)‖) ^ 2 ∂(RepulsiveChaos.markLaw f a)
      ≤ _ := hUI
    _ = 2 * q ^ 2 * (e - c) ^ 2 + 2 * q ^ 2 *
        ∫ z', (∫ u in Ioc c e, arr_weighted_Ac K φ a c e x z' u) ^ 2 ∂(RepulsiveChaos.markLaw f a) := hsplit
    _ ≤ 2 * (1 + 18432 * B) * q ^ 2 * (e - c) * (1 + |Real.log d|) ^ 3 := key
private theorem out_o_tail_short_time {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hf : ChaosData T pad Cf cf f) (hφ : ReferenceFlow T pad f φ)
    {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ)
    {ε d q : ℝ} (hε : 0 < ε) (hd : 0 < d) (hq : 0 ≤ q)
    {a c e : ℝ} (ha : a ∈ paddedWindow T pad) (hc : c ∈ paddedWindow T pad)
    (he : e ∈ paddedWindow T pad) (hce : c ≤ e)
    (x : ℝ → Pos) (hx : Continuous x) :
    (∫ z', (∫ u in c..e, ‖q • outForce χ ζ ε d (x u - (φ u a z').1)‖)^2
      ∂(RepulsiveChaos.markLaw f a)) ≤
      (e-c)^2 * (12 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol * q^2 / d) := by
  let τ := fun u : ℝ => max c (min u e)
  have hτ (u : ℝ) : τ u ∈ Icc c e := ⟨le_max_left _ _, max_le hce (min_le_right _ _)⟩
  have hτeq (u : ℝ) (hu : u ∈ Icc c e) : τ u = u := by
    dsimp [τ]
    rw [min_eq_left hu.2, max_eq_right hu.1]
  have hW : Icc c e ⊆ paddedWindow T pad := fun u hu => ordConnected_Ioo.out hc he hu
  have hJ : Continuous (fun p : ℝ × Phase => φ (τ p.1) a p.2) :=
    (im_cont_var hφ ha hW).comp_continuous
      ((continuous_const.max (continuous_fst.min continuous_const)).prodMk continuous_snd)
      (fun p => ⟨hτ p.1, mem_univ _⟩)
  let E := fun u (z : Phase) => q • outForce χ ζ ε d (x u - (φ (τ u) a z).1)
  let F := fun u z => ‖E u z‖
  let μ := RepulsiveChaos.markLaw f a
  have : IsProbabilityMeasure μ := (RepulsiveChaos.markLaw_facts hf.toRepulsive a ha).1
  have hX : Continuous (fun p : ℝ × Phase => x p.1) := hx.comp continuous_fst
  have hdiff : Measurable (fun p : ℝ × Phase => x p.1 - (φ (τ p.1) a p.2).1) :=
    (hX.sub (continuous_fst.comp hJ)).measurable
  have hOut : Measurable (fun p : ℝ × Phase =>
      outForce χ ζ ε d (x p.1 - (φ (τ p.1) a p.2).1)) :=
    (xt_out_meas hχ hζ hε d).comp hdiff
  have hFm : Measurable (Function.uncurry F) := by
    change Measurable (fun p : ℝ × Phase =>
      ‖q • outForce χ ζ ε d (x p.1 - (φ (τ p.1) a p.2).1)‖)
    exact (hOut.const_smul q).norm
  have hpoint (u : ℝ) (_ : u ∈ Ioc c e) (z : Phase) :
      0 ≤ F u z ∧ F u z ≤ q * (16 / d^2) := by
    refine ⟨norm_nonneg _, ?_⟩
    dsimp [F,E]
    rw [norm_smul, Real.norm_of_nonneg hq]
    exact mul_le_mul_of_nonneg_left (xt_out_le hχ hζ hε hd _).2 hq
  have hmoment (u : ℝ) (hu : u ∈ Ioc c e) :
      (∫ z, (F u z)^2 ∂μ) ≤
        12 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol * q^2 / d := by
    let g := fun z : Phase => ‖outForce χ ζ ε d (x u - z.1)‖^2
    have hg : Measurable g :=
      (((xt_out_meas hχ hζ hε d).comp (measurable_const.sub measurable_fst)).norm).pow_const 2
    have huW := hW (show u ∈ Icc c e from ⟨hu.1.le,hu.2⟩)
    have heq (z : Phase) : F u z ^ 2 = q^2 * g (φ u a z) := by
      dsimp [F,E,g]
      rw [hτeq u ⟨hu.1.le,hu.2⟩, norm_smul, Real.norm_of_nonneg hq, mul_pow]
    simp_rw [heq]
    rw [integral_const_mul, im_transport hf hφ ha huW hg]
    refine (mul_le_mul_of_nonneg_left (xt_sq_mass hf huW hχ hζ hε hd (x u)) (sq_nonneg q)).trans_eq ?_
    rw [inv_div]
    ring
  obtain ⟨_, hGi, hG⟩ := arr_weighted_time μ F hce
    (mul_nonneg hq (by positivity)) hFm hpoint hmoment
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => sq_nonneg _) hGi ?_).trans hG
  filter_upwards [] with z
  have heq : (∫ u in c..e, ‖q • outForce χ ζ ε d (x u - (φ u a z).1)‖) =
      ∫ u in c..e, F u z := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hce] at hu
    simp only [F, E, hτeq u hu]
  rw [heq]

private theorem out_o_tail_short (T pad Cf cf : ℝ) :
    ∃ C u₀ : ℝ, 0 < C ∧ 0 < u₀ ∧
      ∀ {χ ζ : ℝ → ℝ}, RadialCutoff χ → Cutoff ζ →
        ∀ {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase},
        ChaosData T pad Cf cf f → ReferenceFlow T pad f φ →
        ∀ {ε d q : ℝ}, 0 < ε → 0 < d → d ≤ 1 → 0 ≤ q →
        ∀ {a c e : ℝ}, a ∈ paddedWindow T pad → c ∈ paddedWindow T pad →
          e ∈ paddedWindow T pad → c ≤ e → e-c ≤ u₀ → e-c ≤ 1 →
          ∀ x : ℝ → Pos, Continuous x →
          (∫ z', (∫ u in c..e, ‖q • outForce χ ζ ε d (x u - (φ u a z').1)‖)^2
            ∂(RepulsiveChaos.markLaw f a)) ≤ C*q^2*(e-c)*(1+|Real.log d|)^3 := by
  obtain ⟨B,u₀,hB,hu₀,H2⟩ := arr_weighted_two_ball (T := T) (pad := pad) (Cf := Cf) (cf := cf)
  let A := 2*(1+18432*B)
  let D := 12*RepulsiveChaos.rhoBound Cf cf*RepulsiveChaos.ballVol
  let C := max A D
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨C,u₀,hA.trans_le (le_max_left _ _),hu₀,?_⟩
  intro χ ζ hχ hζ f φ hf hφ ε d q hε hd hd₁ hq a c e ha hc he hce hl hl₁ x hx
  let L := e-c
  have hL : 0 ≤ L := sub_nonneg.mpr hce
  by_cases hlong : d ≤ e-c
  · have hrow := (out_o_tail_long hχ hζ hf hφ hB (H2 hf hφ)).2
      hε hd hd₁ hq ha hc he (sub_pos.mp (hd.trans_le hlong)) hl hl₁ hlong x hx
    exact hrow.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg q)) hL)
      (by positivity))
  · have hD : 0 ≤ D := by
      have hrb := RepulsiveChaos.rhoBound_nonneg (cd := cf) hf.C_pos.le
      have hvol := RepulsiveChaos.ballVol_nonneg
      dsimp [D]
      positivity
    have hratio : L/d ≤ 1 := (div_le_one hd).mpr (le_of_lt (lt_of_not_ge hlong))
    have hg : 1 ≤ (1+|Real.log d|)^3 :=
      one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
    calc
      _ ≤ L^2 * (D*q^2/d) := out_o_tail_short_time hf hφ hχ hζ hε hd hq ha hc he hce x hx
      _ = (D*q^2*L)*(L/d) := by ring
      _ ≤ D*q^2*L := mul_le_of_le_one_right (by positivity) hratio
      _ ≤ C*q^2*L := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg q)) hL
      _ ≤ _ := le_mul_of_one_le_right (by positivity : 0 ≤ C*q^2*L) hg

private lemma out_o_tail_abs_integrable (μ : Measure Phase) [IsProbabilityMeasure μ]
    (g : ℝ → Phase → Pos) (hg : Measurable (Function.uncurry g)) {a b M : ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M) (hcap : ∀ t z, ‖g t z‖ ≤ M) :
    Integrable (fun z => (∫ t in a..b, ‖g t z‖)^2) μ := by
  let F (t : ℝ) (z : Phase) := ‖g t z‖
  have hF : Measurable (Function.uncurry F) := hg.norm
  have hFmom (t : ℝ) (_ : t ∈ Ioc a b) : (∫ z, (F t z)^2 ∂μ) ≤ M^2 := by
    have h := integral_mono_of_nonneg (ae_of_all μ fun z => sq_nonneg (F t z)) (integrable_const (M^2))
      (ae_of_all μ fun z => pow_le_pow_left₀ (norm_nonneg _) (hcap t z) 2)
    simpa only [integral_const, probReal_univ, one_smul] using h
  exact (arr_weighted_time μ F hab hM hF (fun t _ z => ⟨norm_nonneg _,hcap t z⟩) hFmom).2.1

private theorem out_o_tail_split {T pad : ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ)
    {ε d q : ℝ} (hε : 0 < ε) (hd : 0 < d) (hq : 0 ≤ q)
    {a c m e : ℝ} (ha : a ∈ paddedWindow T pad) (hc : c ∈ paddedWindow T pad)
    (he : e ∈ paddedWindow T pad) (hcm : c ≤ m) (hme : m ≤ e)
    (x : ℝ → Pos) (hx : Continuous x)
    (μ : Measure Phase) [IsProbabilityMeasure μ] :
    let R (l r : ℝ) := ∫ z, (∫ t in l..r, ‖q • outForce χ ζ ε d (x t - (φ t a z).1)‖)^2 ∂μ
    R c e ≤ 2 * (R c m + R m e) := by
  intro R
  obtain ⟨g,hg,hcap,heq⟩ :=
    arr_weighted_source_clamped hφ hχ hζ hε hd hq ha hc he (hcm.trans hme) x hx
  have hM : 0 ≤ q*(16/d^2) := by positivity
  have hcongr {l r : ℝ} (hl : c ≤ l) (hr : r ≤ e) (hlr : l ≤ r) (z : Phase) :
      (∫ t in l..r, ‖q • outForce χ ζ ε d (x t - (φ t a z).1)‖) =
        ∫ t in l..r, ‖g t z‖ := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hlr] at ht
    exact congrArg norm (heq t ⟨hl.trans ht.1, ht.2.trans hr⟩ z).symm
  let P (z : Phase) := ∫ t in c..m, ‖g t z‖
  let Q (z : Phase) := ∫ t in m..e, ‖g t z‖
  have hPc : Integrable (fun z => (P z)^2) μ := out_o_tail_abs_integrable μ g hg hcm hM hcap
  have hQc : Integrable (fun z => (Q z)^2) μ := out_o_tail_abs_integrable μ g hg hme hM hcap
  have hadd (z : Phase) : (∫ t in c..e, ‖g t z‖) = P z + Q z :=
    (intervalIntegral.integral_add_adjacent_intervals
      (arr_weighted_ui_integrable g hg hcm (fun t _ => hcap t) z).norm
      (arr_weighted_ui_integrable g hg hme (fun t _ => hcap t) z).norm).symm
  have hnorm (z : Phase) : (P z+Q z)^2 ≤ 2 * ((P z)^2 + (Q z)^2) :=
    by nlinarith [sq_nonneg (P z - Q z)]
  dsimp only [R]
  simp_rw [hcongr le_rfl le_rfl (hcm.trans hme), hadd,
    hcongr le_rfl hme hcm, hcongr hcm le_rfl hme]
  change (∫ z, (P z+Q z)^2 ∂μ) ≤
    2 * ((∫ z, (P z)^2 ∂μ) + ∫ z, (Q z)^2 ∂μ)
  rw [← integral_add hPc hQc, ← integral_const_mul]
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    ((hPc.add hQc).const_mul 2) (Filter.Eventually.of_forall hnorm)

private theorem out_o_tail_row_all (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {χ ζ : ℝ → ℝ}, RadialCutoff χ → Cutoff ζ →
        ∀ {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase},
        ChaosData T pad Cf cf f → ReferenceFlow T pad f φ →
        ∀ {ε d q : ℝ}, 0 < ε → 0 < d → d ≤ 1 → 0 ≤ q →
        ∀ {a c e : ℝ}, a ∈ paddedWindow T pad → c ∈ paddedWindow T pad →
          e ∈ paddedWindow T pad → c ≤ e → e-c ≤ 1 →
          ∀ x : ℝ → Pos, Continuous x →
          (∫ z', (∫ u in c..e, ‖q • outForce χ ζ ε d (x u - (φ u a z').1)‖)^2
            ∂(RepulsiveChaos.markLaw f a)) ≤ C*q^2*(e-c)*(1+|Real.log d|)^3 := by
  obtain ⟨C,u₀,hC,hu₀,hshort⟩ := out_o_tail_short T pad Cf cf
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (1/u₀) (show (1:ℝ) < 2 by norm_num)
  have hspan : 1 ≤ (2:ℝ)^K*u₀ := ((div_lt_iff₀ hu₀).mp hK).le
  refine ⟨(2:ℝ)^K*C, mul_pos (by positivity) hC, ?_⟩
  intro χ ζ hχ hζ f φ hf hφ ε d q hε hd hd₁ hq a c e ha hc he hce hlen x hx
  let μ := RepulsiveChaos.markLaw f a
  have : IsProbabilityMeasure μ := (RepulsiveChaos.markLaw_facts hf.toRepulsive a ha).1
  let R (l r : ℝ) :=
    ∫ z, (∫ t in l..r, ‖q • outForce χ ζ ε d (x t - (φ t a z).1)‖)^2 ∂μ
  let A := C*q^2*(1+|Real.log d|)^3
  have hlevels (k : ℕ) : ∀ l r : ℝ, l ∈ paddedWindow T pad → r ∈ paddedWindow T pad →
      l ≤ r → r-l ≤ 1 → r-l ≤ (2:ℝ)^k*u₀ → R l r ≤ (2:ℝ)^k*A*(r-l) := by
    induction k with
    | zero =>
      intro l r hl hr hlr h₁ h₂
      have hu : r-l ≤ u₀ := by simpa only [pow_zero,one_mul] using h₂
      refine (hshort hχ hζ hf hφ hε hd hd₁ hq ha hl hr hlr hu h₁ x hx).trans_eq ?_
      dsimp [A]
      rw [pow_zero]
      ring
    | succ k ih =>
      intro l r hl hr hlr h₁ h₂
      let m := (l+r)/2
      have hlm : l ≤ m := by dsimp [m]; linarith
      have hmr : m ≤ r := by dsimp [m]; linarith
      have hm := ordConnected_Ioo.out hl hr (show m ∈ Icc l r from ⟨hlm,hmr⟩)
      rw [pow_succ] at h₂
      have hℓ : m-l ≤ (2:ℝ)^k*u₀ := by dsimp [m]; nlinarith
      have hr' : r-m ≤ (2:ℝ)^k*u₀ := by dsimp [m]; nlinarith
      calc
        _ ≤ 2 * (R l m + R m r) :=
          out_o_tail_split hφ hχ hζ hε hd hq ha hl hr hlm hmr x hx μ
        _ ≤ 2 * ((2:ℝ)^k*A*(m-l) + (2:ℝ)^k*A*(r-m)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (ih l m hl hm hlm (by linarith) hℓ)
              (ih m r hm hr hmr (by linarith) hr')) (by norm_num)
        _ = _ := by rw [pow_succ]; ring
  exact (hlevels K c e hc he hce hlen (hlen.trans hspan)).trans_eq (by dsimp [A]; ring)


theorem out_o_tail_second (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0<C ∧ ∀ {N : ℕ}, 2≤N → ∀ (E : Env) (I : Step N),
      E.Good pad Cf cf → E.T = T → I.InTime E.T → 0<I.h → I.h ≤ 1 →
      ∀ d : ℝ, charge N ≤ d → d ≤ 1 → ∀ (b : Bool) (J : Finset (Fin N)) (x : Phase)
        (w : ℝ → ℝ), Continuous w → (∀ u ∈ Icc I.a I.b, |w u| ≤ 1) →
        let μ := RepulsiveChaos.markLaw E.f (I.from' b)
        let g := fun u (z : Phase) => w u • (charge N • outForce χ E.ζ (E.ε N) d
          ((E.φ u (I.from' b) x).1 - (E.φ u (I.from' b) z).1))
        (∫ Z, ‖arr_weighted_Z μ J g I.a I.b Z‖^2 ∂productLaw E.f (I.from' b) N) ≤
          C*logScale N^3*charge N*I.h := by
  obtain ⟨C,hC,hrow⟩ := out_o_tail_row_all T pad Cf cf
  refine ⟨8*C, by positivity, ?_⟩
  intro N hn E I hE hT ht hh hh₁ d hqd hd₁ b J x w hw hw₁ μ g
  subst T
  let s := I.from' b
  let q := charge N
  have hn₀ : (0 : ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hq : 0 < q := inv_pos.mpr hn₀
  have hd : 0 < d := hq.trans_le hqd
  have hε : 0 < E.ε N := Real.rpow_pos_of_pos hn₀ _
  have hs := miss_padded hE ht (miss_from_mem ht b)
  have ha := miss_padded hE ht (left_mem_Icc.mpr ht.order)
  have hb := miss_padded hE ht (right_mem_Icc.mpr ht.order)
  obtain ⟨hprob, hprod⟩ := RepulsiveChaos.markLaw_facts hE.data.toRepulsive s hs
  letI : IsProbabilityMeasure μ := hprob
  let c (t : ℝ) := max I.a (min t I.b)
  have hc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hcm (t : ℝ) : c t ∈ Icc I.a I.b := ⟨le_max_left _ _,max_le ht.order (min_le_right _ _)⟩
  have hce (t : ℝ) (ht' : t ∈ Icc I.a I.b) : c t = t := by
    simp [c, min_eq_left ht'.2, max_eq_right ht'.1]
  let X (t : ℝ) := (E.φ (c t) s x).1
  have hX : Continuous X := by
    have hc' := visit_flow_continuous_on_clock hE.flow hs c hc
      (fun t => miss_padded hE ht (hcm t))
    exact (hc'.comp (continuous_const.prodMk continuous_id)).fst
  obtain ⟨g₀,hg₀,hgB,hgEq⟩ := arr_weighted_source_clamped hE.flow hχ hE.cut hε hd hq.le hs ha hb ht.order X hX
  let M := q*(16/d^2)
  have hM : 0 ≤ M := by unfold M; positivity
  let G (u : ℝ) (z : Phase) := w u • g₀ u z
  have hG : Measurable (Function.uncurry G) := (hw.measurable.comp measurable_fst).smul hg₀
  have hGcap (u : ℝ) (hu : u ∈ Icc I.a I.b) (z : Phase) : ‖G u z‖ ≤ ‖g₀ u z‖ := by
    unfold G
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw₁ u hu)
  have hGEq (u : ℝ) (hu : u ∈ Icc I.a I.b) (z : Phase) : G u z = g u z := by
    simp only [G,hgEq u hu z,X,hce u hu,s,g,q]
  have hZ (Z : Config N) : arr_weighted_Z μ J G I.a I.b Z = arr_weighted_Z μ J g I.a I.b Z := by
    unfold arr_weighted_Z
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le ht.order] at hu
    simp_rw [hGEq u hu]
  have hUi (z : Phase) : ‖arr_weighted_ui G I.a I.b z‖ ≤ ∫ u in I.a..I.b, ‖g₀ u z‖ := by
    unfold arr_weighted_ui
    exact intervalIntegral.norm_integral_le_of_norm_le ht.order
      (ae_of_all _ fun u hu => hGcap u ⟨hu.1.le,hu.2⟩ z)
      (arr_weighted_ui_integrable g₀ hg₀ ht.order (fun t _ => hgB t) z).norm
  have hInt : Integrable (fun z => (∫ u in I.a..I.b, ‖g₀ u z‖)^2) μ :=
    out_o_tail_abs_integrable μ g₀ hg₀ ht.order hM hgB
  have hUi2 : (∫ z, ‖arr_weighted_ui G I.a I.b z‖^2 ∂μ) ≤
      ∫ z, (∫ u in I.a..I.b, ‖g₀ u z‖)^2 ∂μ :=
    integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _) hInt
      (ae_of_all _ fun z => pow_le_pow_left₀ (norm_nonneg _) (hUi z) 2)
  have hEq (z : Phase) : (∫ u in I.a..I.b, ‖g₀ u z‖) =
      ∫ u in I.a..I.b, ‖q • outForce χ E.ζ (E.ε N) d (X u-(E.φ u s z).1)‖ := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le ht.order] at hu
    exact congrArg norm (hgEq u hu z)
  have hRow := hrow hχ hE.cut hE.data hE.flow hε hd hd₁ hq.le hs ha hb ht.order
    (ht.length.trans hh₁) X hX
  have hmoment := (arr_weighted_increments μ J G hG ht.order hM
    (fun u hu z => (hGcap u hu z).trans (hgB u z))).2 I.a (left_mem_Icc.mpr ht.order)
      I.b (right_mem_Icc.mpr ht.order)
  have hz : ∀ Z : Config N, arr_weighted_Z μ J G I.a I.a Z = 0 := by
    intro Z
    simp [arr_weighted_Z]
  simp_rw [hz,sub_zero,hZ] at hmoment
  rw [hprod N]
  refine hmoment.2.trans ((mul_le_mul_of_nonneg_left hUi2 (Nat.cast_nonneg _)).trans ?_)
  simp_rw [hEq]
  have hlog : |Real.log d| ≤ logScale N := by
    have hlogq := Real.log_le_log hq hqd
    change Real.log ((N : ℝ)⁻¹) ≤ Real.log d at hlogq
    rw [Real.log_inv] at hlogq
    rw [abs_of_nonpos (Real.log_nonpos hd.le hd₁)]
    exact (neg_le.mp hlogq).trans (Real.log_le_log hn₀ (by linarith))
  have hL := st_logScale_one hn
  have hlogcub : (1+|Real.log d|)^3 ≤ 8*logScale N^3 := by
    have h := pow_le_pow_left₀ (show 0 ≤ 1 + |Real.log d| by positivity)
      (show 1 + |Real.log d| ≤ 2*logScale N by linarith) 3
    exact h.trans_eq (by ring)
  have hNq : (N : ℝ)*q = 1 := mul_inv_cancel₀ hn₀.ne'
  calc
    _ ≤ (N : ℝ)*(C*q^2*(I.b-I.a)*(1+|Real.log d|)^3) := mul_le_mul_of_nonneg_left hRow (Nat.cast_nonneg _)
    _ = (C*q*(I.b-I.a))*(1+|Real.log d|)^3 := by
      calc
        _ = ((N : ℝ)*q)*((C*q*(I.b-I.a))*(1+|Real.log d|)^3) := by ring
        _ = _ := by rw [hNq, one_mul]
    _ ≤ (C*q*I.h)*(8*logScale N^3) := mul_le_mul
      (mul_le_mul_of_nonneg_left ht.length (by positivity)) hlogcub (by positivity) (by positivity)
    _ = _ := by change _ = 8*C*logScale N^3*q*I.h; ring

end ChaosF.Proofs

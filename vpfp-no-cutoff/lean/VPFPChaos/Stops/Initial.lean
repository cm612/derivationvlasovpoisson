module

public import VPFPChaos.Stops.Defs
import VPFPChaos.Hierarchy.FluxKernel
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Initial estimates for the stopped particle law. -/

@[expose] public section

namespace VPFPChaos.Stops

open CoulombCutoff VPFPChaos.Hierarchy MeasureTheory Set
open scoped ENNReal

variable {I : Interaction}

private theorem nuH_event_le (D : ExitData I) {E : Set (UH D.N)} {F : Set (Config D.N)}
    (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : ∀ z Y B, (thetaInit I D.N z Y B, B0eff I.geom B) ∈ E → z ∈ F) :
    D.ν E ≤ (Measure.pi fun _ : Fin D.N => initialMeasure D.fIn) F := by
  let μ := Measure.pi fun _ : Fin D.N => initialMeasure D.fIn
  haveI : IsProbabilityMeasure unifBall := unifBall_isProbabilityMeasure
  have hf : Measurable (fun q : Config D.N × (Pos × Pos) =>
      (thetaInit I D.N q.1 q.2.1 q.2.2, B0eff I.geom q.2.2)) :=
    (measurable_thetaInit I D.N).prodMk
      ((measurable_B0eff I.geom).comp (measurable_snd.comp measurable_snd))
  change ((μ.restrict _).prod (unifBall.prod unifBall) |>.map _) E ≤ μ F
  rw [Measure.map_apply hf hE]
  calc
    _ ≤ (μ.restrict _).prod (unifBall.prod unifBall) (F ×ˢ univ) :=
      measure_mono (fun q hq => ⟨h q.1 q.2.1 q.2.2 hq, mem_univ _⟩)
    _ ≤ μ F := by
      rw [Measure.prod_prod, measure_univ, mul_one]
      exact Measure.restrict_le_self _

private theorem initial_tail {G : Geometry} {α Mα Λ : ℝ} {f : Phase → ℝ}
    (hf : IsInitialDensity G α Mα Λ f) (hα : 0 < α) {s : ℝ} (hs : 0 ≤ s) :
    initialMeasure f {z | s ≤ ‖z.2‖} ≤
      ENNReal.ofReal (Mα * Real.exp (-(α * s ^ 2))) := by
  obtain ⟨hfm, hfn, _, _, _, hm⟩ := hf
  let g (z : Phase) := ENNReal.ofReal (Real.exp (α * ‖z.2‖ ^ 2))
  have hgm : Measurable g := by dsimp [g]; fun_prop
  have hh : ∫⁻ z, g z ∂(initialMeasure f) ≤ ENNReal.ofReal Mα := by
    unfold initialMeasure
    have hme : Measurable (fun z => ENNReal.ofReal (f z)) := ENNReal.measurable_ofReal.comp hfm
    rw [lintegral_withDensity_eq_lintegral_mul _ hme hgm]
    refine le_trans (le_of_eq (lintegral_congr fun z => ?_)) hm
    change ENNReal.ofReal (f z) * ENNReal.ofReal (Real.exp (α * ‖z.2‖ ^ 2)) = _
    rw [mul_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  let a := ENNReal.ofReal (Real.exp (α * s ^ 2))
  have hsub : {z : Phase | s ≤ ‖z.2‖} ⊆ {z | a ≤ g z} := by
    intro z hz
    change s ≤ ‖z.2‖ at hz
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by
      gcongr))
  have hmul : a * initialMeasure f {z | s ≤ ‖z.2‖} ≤ ENNReal.ofReal Mα :=
    (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans ((mul_meas_ge_le_lintegral hgm a).trans hh)
  have ha0 : a ≠ 0 := by simp [a, ENNReal.ofReal_eq_zero, Real.exp_pos]
  have haT : a ≠ ⊤ := ENNReal.ofReal_ne_top
  calc
    _ = a⁻¹ * (a * initialMeasure f {z | s ≤ ‖z.2‖}) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel ha0 haT, one_mul]
    _ ≤ a⁻¹ * ENNReal.ofReal Mα := mul_le_mul_of_nonneg_left hmul zero_le
    _ = _ := by
      dsimp [a]
      rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm (Real.exp _) Mα]

/-- The initial speed condition follows from the exponential velocity moment. -/
theorem initial_speed (α Mα Λ : ℝ) (hα : 0 < α) :
    ∃ M1 C : ℝ, ∃ N0 : ℕ, ∀ D : ExitData I, D.α = α → D.Mα = Mα → D.Λ = Λ →
      M1 ≤ D.M → N0 ≤ D.N →
      D.ν {u | BadV I.geom D.N D.M u.2 u.1} ≤
        ENNReal.ofReal (C * (D.N : ℝ) ^ (-(10 : ℝ))) := by
  let M1 := Real.sqrt (11 / α)
  refine ⟨M1, max Mα 0, 1, fun D hDα hDMα hDΛ hM hN => ?_⟩
  let s := D.M * Real.sqrt (Lg D.N)
  let F : Set Phase := {z | s ≤ ‖z.2‖}
  have hFm : MeasurableSet F := measurableSet_le measurable_const measurable_snd.norm
  have hN' : (1 : ℝ) ≤ D.N := by exact_mod_cast hN
  have hLg : 0 ≤ Lg D.N := Real.log_nonneg hN'
  have hs : 0 ≤ s := mul_nonneg (by linarith [D.hM]) (Real.sqrt_nonneg _)
  have hf : IsInitialDensity I.geom α Mα Λ D.fIn := by simpa [hDα, hDMα, hDΛ] using D.hf
  haveI : IsProbabilityMeasure (initialMeasure D.fIn) := initialMeasure_isProb _ hf.2.2.2.2.1
  let μ := Measure.pi fun _ : Fin D.N => initialMeasure D.fIn
  have hE : D.ν {u | BadV I.geom D.N D.M u.2 u.1} ≤ μ (⋃ i : Fin D.N, Function.eval i ⁻¹' F) := by
    have hbad : MeasurableSet {u : UH D.N | BadV I.geom D.N D.M u.2 u.1} := by
      suffices {u : UH D.N | BadV I.geom D.N D.M u.2 u.1} =
        ⋃ i : Fin D.N, {u : UH D.N | s ≤ ‖(u.1 i).2 - B0eff I.geom u.2‖} by
        rw [this]
        exact MeasurableSet.iUnion fun i => measurableSet_le measurable_const
          (((measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst)).sub
            ((measurable_B0eff _).comp measurable_snd)).norm)
      ext u
      simp [BadV, s]
    refine nuH_event_le D hbad (MeasurableSet.iUnion fun i =>
      (measurable_pi_apply i) hFm) ?_
    rintro z Y B ⟨i, hi⟩
    refine mem_iUnion.2 ⟨i, ?_⟩
    change s ≤ ‖(thetaInit I D.N z Y B i).2 - B0eff I.geom (B0eff I.geom B)‖ at hi
    change s ≤ ‖(z i).2‖
    by_cases ht : I.geom = .torus
    · simpa [thetaInit, B0eff, ht] using hi
    · simpa [thetaInit, B0eff, ht, Nat.pos_of_neZero D.N] using hi
  have hMP (i : Fin D.N) : MeasurePreserving (Function.eval i) μ (initialMeasure D.fIn) :=
    measurePreserving_eval (fun _ => initialMeasure D.fIn) i
  have hcount : μ (⋃ i : Fin D.N, Function.eval i ⁻¹' F) ≤
      (D.N : ℝ≥0∞) * initialMeasure D.fIn F := by
    refine (measure_iUnion_le _).trans_eq ?_
    have he (i : Fin D.N) : μ (Function.eval i ⁻¹' F) = initialMeasure D.fIn F := by
      rw [← (hMP i).map_eq, Measure.map_apply (hMP i).measurable hFm]
    simp [he, nsmul_eq_mul]
  refine hE.trans (hcount.trans ?_)
  have htail := initial_tail hf hα hs
  have hscale : 11 ≤ α * D.M ^ 2 := by
    have hM0 : 0 ≤ M1 := Real.sqrt_nonneg _
    have hM1 : M1 ^ 2 = 11 / α := Real.sq_sqrt (by positivity)
    have hsq : M1 ^ 2 ≤ D.M ^ 2 := by gcongr
    calc
      11 = α * M1 ^ 2 := by rw [hM1]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq hα.le
  have hx : Real.exp (-(α * s ^ 2)) ≤ (D.N : ℝ) ^ (-(11 : ℝ)) := by
    rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < D.N)]
    apply Real.exp_le_exp.2
    dsimp [s]
    rw [mul_pow, Real.sq_sqrt hLg, ← mul_assoc]
    calc
      _ ≤ -(11 * Lg D.N) := neg_le_neg (mul_le_mul_of_nonneg_right hscale hLg)
      _ = _ := by simp [Lg, mul_comm]
  have hn1 : ENNReal.ofReal (D.N : ℝ) = (D.N : ℝ≥0∞) := by simp
  have hnonneg : 0 ≤ max Mα 0 := le_max_right _ _
  calc
    _ ≤ (D.N : ℝ≥0∞) * ENNReal.ofReal (Mα * Real.exp (-(α * s ^ 2))) :=
      mul_le_mul_of_nonneg_left htail zero_le
    _ ≤ (D.N : ℝ≥0∞) * ENNReal.ofReal (max Mα 0 * (D.N : ℝ) ^ (-(11 : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ zero_le
      apply ENNReal.ofReal_le_ofReal
      exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left hx hnonneg)
    _ = _ := by
      rw [← hn1, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ D.N)]
      congr 1
      have hnpos : (0 : ℝ) < D.N := by linarith
      have hp : (D.N : ℝ) * (D.N : ℝ) ^ (-(11 : ℝ)) = (D.N : ℝ) ^ (-(10 : ℝ)) := by
        conv_lhs => lhs; rw [← Real.rpow_one (D.N : ℝ)]
        rw [← Real.rpow_add hnpos]
        norm_num
      rw [← hp]
      ring


/-- The phase density is bounded, but its spatial marginal need not be bounded.
A global Gaussian moment controls every finite spatial Lp norm instead. -/
private theorem initial_position_lp (α Mα Λ p : ℝ) (hα : 0 < α) (hp : 1 < p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (G : Geometry) (f : Phase → ℝ),
      IsInitialDensity G α Mα Λ f →
        ∃ ρ : Pos → ℝ≥0∞, Measurable ρ ∧ (∀ x ∉ G.cell, ρ x = 0) ∧
          marginalX (initialMeasure f) = volume.withDensity ρ ∧
          (∫⁻ x : Pos, ρ x ^ p) ≤ C := by
  let q := p / (p - 1)
  have hc : p.HolderConjugate q :=
    Real.holderConjugate_iff.mpr ⟨hp, by dsimp [q]; field_simp; ring⟩
  let B (v : Pos) := ENNReal.ofReal (max Λ 0 * Real.exp (-(α / (p - 1)) * ‖v‖ ^ 2))
  let K := ∫⁻ v : Pos, B v
  have hmB : Measurable B := by dsimp [B]; fun_prop
  have hK : K ≠ ⊤ := by
    dsimp [K, B]
    simp_rw [ENNReal.ofReal_mul (le_max_right Λ 0)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (gauss_lintegral_lt_top _ (by positivity))).ne
  refine ⟨K ^ (p / q) * ENNReal.ofReal Mα,
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hK)
      ENNReal.ofReal_lt_top).ne, ?_⟩
  intro G f hf
  obtain ⟨hfm, hfn, hfΛ, hfG, _, hmoment⟩ := hf
  let F (z : Phase) := ENNReal.ofReal (f z)
  let H (z : Phase) := ENNReal.ofReal (Real.exp (α * ‖z.2‖ ^ 2) * f z)
  let ρ (x : Pos) := ∫⁻ v : Pos, F (x,v)
  have hF : Measurable F := ENNReal.measurable_ofReal.comp hfm
  have hH : Measurable H := by dsimp [H]; fun_prop
  have hρ : Measurable ρ := hF.lintegral_prod_right'
  refine ⟨ρ, hρ, fun x hx => ?_, ?_, ?_⟩
  · dsimp [ρ]
    have hz (v : Pos) : F (x, v) = 0 := by
      have hv : (x,v) ∉ G.domain := fun h => hx h.1
      simp [F, hfG (x,v) hv]
    simp [hz]
  · ext s hs
    unfold marginalX initialMeasure
    rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs),
      withDensity_apply _ hs]
    have he : Prod.fst ⁻¹' s = s ×ˢ (univ : Set Pos) := by ext z; simp
    rw [he, Measure.volume_eq_prod, ← Measure.prod_restrict s univ, Measure.restrict_univ,
      lintegral_prod _ hF.aemeasurable]
  · have hpt (x : Pos) : ρ x ≤ (∫⁻ v : Pos, H (x,v)) ^ (1 / p) * K ^ (1 / q) := by
      calc
        _ ≤ ∫⁻ v : Pos, H (x,v) ^ (1 / p) * B v ^ (1 / q) := by
          apply lintegral_mono
          intro v
          have hf0 := hfn (x,v)
          have hLe : F (x,v) ≤ ENNReal.ofReal (max Λ 0) :=
            ENNReal.ofReal_le_ofReal ((hfΛ _).trans (le_max_left _ _))
          have hp0 : 0 ≤ 1 / p := by positivity
          have hq0 : 0 ≤ 1 / q := by have := hc.symm.pos; positivity
          dsimp [H, B]
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (le_max_right Λ 0),
            ENNReal.mul_rpow_of_nonneg _ _ hp0, ENNReal.mul_rpow_of_nonneg _ _ hq0]
          change F (x,v) ≤ _ * F (x,v) ^ (1 / p) * _
          have hdom :
              ENNReal.ofReal (Real.exp (α * ‖v‖ ^ 2)) ^ (1 / p) * F (x,v) ^ (1 / p) *
                (F (x,v) ^ (1 / q) * ENNReal.ofReal (Real.exp (-(α / (p - 1)) * ‖v‖ ^ 2)) ^ (1 / q))
                ≤ ENNReal.ofReal (Real.exp (α * ‖v‖ ^ 2)) ^ (1 / p) * F (x,v) ^ (1 / p) *
                (ENNReal.ofReal (max Λ 0) ^ (1 / q) *
                  ENNReal.ofReal (Real.exp (-(α / (p - 1)) * ‖v‖ ^ 2)) ^ (1 / q)) := by
            gcongr
          refine Eq.trans_le ?_ hdom
          rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
            ← Real.exp_mul, ← Real.exp_mul]
          have hex : α * ‖v‖ ^ 2 * (1 / p) + -(α / (p - 1)) * ‖v‖ ^ 2 * (1 / q) = 0 := by
            dsimp [q]
            field_simp
            <;> ring
          have hexp : ENNReal.ofReal (Real.exp (α * ‖v‖ ^ 2 * (1 / p))) *
              ENNReal.ofReal (Real.exp (-(α / (p - 1)) * ‖v‖ ^ 2 * (1 / q))) = 1 := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hex, Real.exp_zero,
              ENNReal.ofReal_one]
          calc
            _ = F (x,v) ^ (1 / p) * F (x,v) ^ (1 / q) := by
              rw [← ENNReal.rpow_add_of_nonneg _ _ hp0 hq0]
              rw [show 1 / p + 1 / q = 1 from (by simpa only [one_div] using hc.inv_add_inv_eq_one), ENNReal.rpow_one]
            _ = ENNReal.ofReal (Real.exp (α * ‖v‖ ^ 2 * (1 / p))) * F (x,v) ^ (1 / p) *
                (F (x,v) ^ (1 / q) * ENNReal.ofReal (Real.exp (-(α / (p - 1)) * ‖v‖ ^ 2 * (1 / q)))) := by
              rw [show ∀ a b c d : ℝ≥0∞, a * b * (c * d) = (a * d) * (b * c) by
                intros; ac_rfl, hexp, one_mul]
        _ ≤ _ := by
          have hmx : Measurable (fun v : Pos => H (x,v)) := hH.comp (measurable_const.prodMk measurable_id)
          have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure Pos) hc
            ((hmx.pow_const (1 / p)).aemeasurable)
            ((hmB.pow_const (1 / q)).aemeasurable)
          change (∫⁻ v : Pos, H (x,v) ^ (1 / p) * B v ^ (1 / q)) ≤ _
          simpa only [Pi.mul_apply, ← ENNReal.rpow_mul, one_div_mul_cancel hc.ne_zero,
            one_div_mul_cancel hc.symm.ne_zero, ENNReal.rpow_one, K] using hh
    calc
      (∫⁻ x : Pos, ρ x ^ p) ≤ ∫⁻ x : Pos, K ^ (p / q) * (∫⁻ v : Pos, H (x,v)) := by
        apply lintegral_mono
        intro x
        refine (ENNReal.rpow_le_rpow (hpt x) hc.nonneg).trans_eq ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hc.nonneg, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hc.ne_zero, ENNReal.rpow_one, show 1 / q * p = p / q by ring,
          mul_comm]
      _ ≤ _ := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg (by positivity) hK).ne,
          lintegral_lintegral hH.aemeasurable, ← Measure.volume_eq_prod]
        exact mul_le_mul_of_nonneg_left hmoment zero_le


private theorem initial_coord_map {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {k n : ℕ} (e : Fin k ↪ Fin n) :
    MeasurePreserving (fun z : Fin n → X => fun i => z (e i))
      (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  classical
  have hm : Measurable (fun z : Fin n → X => fun i => z (e i)) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (e i)
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  let t (j : Fin n) := if h : j ∈ Set.range e then s (Classical.choose h) else Set.univ
  have he (i : Fin k) : t (e i) = s i := by
    have hi : e i ∈ Set.range e := ⟨i,rfl⟩
    rw [show t (e i) = s (Classical.choose hi) from dif_pos hi,
      e.injective (Classical.choose_spec hi)]
  have hset : (fun z : Fin n → X => fun i => z (e i)) ⁻¹' Set.pi univ s =
      ((Finset.univ.map e : Finset (Fin n)) : Set (Fin n)).pi t := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies,
      Finset.mem_coe, Finset.mem_map]
    constructor
    · intro hz j hj
      obtain ⟨i,_,rfl⟩ := hj
      simpa only [he] using hz i
    · intro hz i
      simpa only [he] using hz (e i) ⟨i, Finset.mem_univ _,rfl⟩
  rw [Measure.map_apply hm ((measurableSet_pi countable_univ).2 (Or.inl fun i _ => hs i)), hset,
    Measure.pi_pi_finset, Finset.prod_map]
  simp only [Function.Embedding.coeFn_mk, he]

private theorem rd_theta (I : Interaction) (N : ℕ) [NeZero N] (z : Config N)
    (Y B : Pos) (i j : Fin N) :
    rd I.geom (thetaInit I N z Y B i).1 (thetaInit I N z Y B j).1 =
      rd I.geom (z i).1 (z j).1 := by
  by_cases ht : I.geom = .torus
  · simp [thetaInit, ht]
  · simp only [thetaInit, if_neg ht, dif_pos (Nat.pos_of_neZero N), rd]
    congr 1
    abel

private def closeSet (G : Geometry) (s : ℝ) (x : Pos) : Set Pos :=
  {y | rd G x y ≤ s}

private theorem measurable_closeSet (G : Geometry) (s : ℝ) (x : Pos) :
    MeasurableSet (closeSet G s x) :=
  measurableSet_le (((rd_continuous G).comp (continuous_const.prodMk continuous_id)).measurable)
    measurable_const

private theorem closeSet_volume_le (G : Geometry) (x : Pos) {s : ℝ} (hs : 0 < s) :
    ((volume : Measure Pos).restrict G.cell) (closeSet G s x) ≤
      (8 * volume (Metric.ball (0 : Pos) 1)) * ENNReal.ofReal s ^ (3 : ℕ) := by
  have hsub : closeSet G s x ⊆ {y | rd G x y < 2 * s} := fun y hy =>
    lt_of_le_of_lt (show rd G x y ≤ s from hy) (by linarith)
  have hm : MeasurableSet {y | rd G x y < 2 * s} :=
    measurableSet_lt (((rd_continuous G).comp (continuous_const.prodMk continuous_id)).measurable)
      measurable_const
  refine (measure_mono hsub).trans ?_
  rw [Measure.restrict_apply hm]
  have h := show volume ({y | rd G x y < 2 * s} ∩ G.cell) ≤
      ENNReal.ofReal ((2 * s)^3) * volume (Metric.ball (0 : Pos) 1) by
    cases G
    · exact vol_rd_cell_le_whole x _ (by positivity)
    · exact vol_rd_cell_le_torus x _ (by positivity)
  refine h.trans_eq ?_
  rw [mul_pow, ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)^3), ENNReal.ofReal_pow hs.le]
  norm_num only [ENNReal.ofReal_ofNat, Nat.reducePow]
  rw [mul_assoc, mul_assoc, mul_comm (ENNReal.ofReal s ^ (3 : ℕ))]

private theorem cell_density (G : Geometry) {ρ : Pos → ℝ≥0∞} (hρ : Measurable ρ)
    (hρG : ∀ x ∉ G.cell, ρ x = 0) :
    (volume : Measure Pos).withDensity ρ = ((volume : Measure Pos).restrict G.cell).withDensity ρ := by
  ext s hs
  have hG : MeasurableSet G.cell := by
    cases G
    · exact MeasurableSet.univ
    · exact measurableSet_cell_torus
  rw [withDensity_apply _ hs, withDensity_apply _ hs, Measure.restrict_restrict hs,
    ← lintegral_indicator hs, ← lintegral_indicator (hs.inter hG)]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ s <;> by_cases hy : x ∈ G.cell <;> simp [hx, hy, hρG]


private theorem closeSet_symm (G : Geometry) (s : ℝ) (x y : Pos) :
    y ∈ closeSet G s x ↔ x ∈ closeSet G s y := by
  change (rd G x y ≤ s ↔ rd G y x ≤ s)
  rw [rd_comm]

private theorem measurable_closeRel (G : Geometry) (s : ℝ) :
    MeasurableSet {p : Pos × Pos | rd G p.1 p.2 ≤ s} :=
  measurableSet_le (rd_continuous G).measurable measurable_const

private theorem measurable_close_integral (G : Geometry) (s : ℝ) (μ : Measure Pos) [SFinite μ]
    {K : Pos × Pos → ℝ≥0∞} (hK : Measurable K) :
    Measurable (fun x => ∫⁻ y in closeSet G s x, K (x,y) ∂μ) := by
  let R : Set (Pos × Pos) := {p | rd G p.1 p.2 ≤ s}
  have hm := (hK.indicator (measurable_closeRel G s)).lintegral_prod_right' (ν := μ)
  convert hm using 1
  ext x
  rw [← lintegral_indicator (measurable_closeSet G s x)]
  apply lintegral_congr
  intro y
  by_cases h : y ∈ closeSet G s x
  · rw [indicator_of_mem h, indicator_of_mem (show (x,y) ∈ R from h)]
  · rw [indicator_of_notMem h, indicator_of_notMem (show (x,y) ∉ R from h)]

private theorem close_young (G : Geometry) (s : ℝ) (μ : Measure Pos) [SFinite μ]
    (V : ℝ≥0∞) (hV : ∀ x, μ (closeSet G s x) ≤ V)
    {ρ : Pos → ℝ≥0∞} (hρ : Measurable ρ) {m : ℝ} (hm : 0 < m) :
    (∫⁻ x, ∫⁻ y in closeSet G s x, ρ x * ρ y ^ m ∂μ ∂μ) ≤
      V * ∫⁻ x, ρ x ^ (m + 1) ∂μ := by
  let H := fun x => ρ x ^ (m + 1)
  let p := m + 1
  let q := 1 + m⁻¹
  have hpq : p.HolderConjugate q := by
    refine Real.holderConjugate_iff.2 ⟨by dsimp [p]; linarith, ?_⟩
    dsimp [p, q]
    field_simp
    <;> ring
  have hHm : Measurable H := hρ.pow_const _
  let a := (ENNReal.ofReal p)⁻¹
  let b := (ENNReal.ofReal q)⁻¹
  have hab : a + b = 1 := by
    dsimp [a,b]
    rw [← ENNReal.ofReal_inv_of_pos hpq.pos, ← ENNReal.ofReal_inv_of_pos hpq.symm.pos,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hpq.nonneg) (inv_nonneg.mpr hpq.symm.nonneg),
      hpq.inv_add_inv_eq_one, ENNReal.ofReal_one]
  have hpt (x y : Pos) : ρ x * ρ y ^ m ≤ a * H x + b * H y := by
    have h := ENNReal.young_inequality (ρ x) (ρ y ^ m) hpq
    rw [← ENNReal.rpow_mul, show m * q = m + 1 by dsimp [q]; field_simp] at h
    simpa [a, b, H, p, div_eq_mul_inv, mul_comm] using h
  have hconst (K : Pos → ℝ≥0∞) (hK : Measurable K) :
      (∫⁻ x, ∫⁻ _y in closeSet G s x, K x ∂μ ∂μ) ≤
        V * ∫⁻ x, K x ∂μ := by
    calc
      _ ≤ ∫⁻ x, V * K x ∂μ := by
        apply lintegral_mono
        intro x
        change (∫⁻ _y in closeSet G s x, K x ∂μ) ≤ V * K x
        rw [setLIntegral_const, mul_comm (K x)]
        exact mul_le_mul_of_nonneg_right (hV x) zero_le
      _ = _ := lintegral_const_mul _ hK
  let R : Set (Pos × Pos) := {p | rd G p.1 p.2 ≤ s}
  have hR : MeasurableSet R := measurable_closeRel G s
  have hflip (K : Pos → ℝ≥0∞) (hK : Measurable K) :
      (∫⁻ x, ∫⁻ y in closeSet G s x, K y ∂μ ∂μ) =
        ∫⁻ y, ∫⁻ _x in closeSet G s y, K y ∂μ ∂μ := by
    let F := R.indicator (fun z => K z.2)
    have hF : Measurable F := (hK.comp measurable_snd).indicator hR
    have hsw := lintegral_lintegral_swap (μ := μ) (ν := μ)
      (f := fun x y => F (x,y)) hF.aemeasurable
    change (∫⁻ x, ∫⁻ y, F (x,y) ∂μ ∂μ) = ∫⁻ y, ∫⁻ x, F (x,y) ∂μ ∂μ at hsw
    have hk₁ (x : Pos) : (∫⁻ y, F (x,y) ∂μ) = ∫⁻ y in closeSet G s x, K y ∂μ := by
      rw [← lintegral_indicator (measurable_closeSet G s x)]
      apply lintegral_congr
      intro y
      by_cases hy : y ∈ closeSet G s x
      · rw [indicator_of_mem hy, show F (x,y) = K y from indicator_of_mem (show (x,y) ∈ R from hy) _]
      · rw [indicator_of_notMem hy, show F (x,y) = 0 from indicator_of_notMem (show (x,y) ∉ R from hy) _]
    have hk₂ (y : Pos) : (∫⁻ x, F (x,y) ∂μ) = ∫⁻ x in closeSet G s y, K y ∂μ := by
      rw [← lintegral_indicator (measurable_closeSet G s y)]
      apply lintegral_congr
      intro x
      have e : (x,y) ∈ R ↔ x ∈ closeSet G s y := closeSet_symm G s x y
      by_cases hx : x ∈ closeSet G s y
      · rw [indicator_of_mem hx, show F (x,y) = K y from indicator_of_mem (e.mpr hx) _]
      · rw [indicator_of_notMem hx, show F (x,y) = 0 from indicator_of_notMem (fun h => hx (e.mp h)) _]
    simpa only [hk₁, hk₂] using hsw
  have hmA : Measurable (fun x => ∫⁻ _y in closeSet G s x, a * H x ∂μ) :=
    measurable_close_integral G s μ ((hHm.comp measurable_fst).const_mul _)
  calc
    _ ≤ ∫⁻ x, (∫⁻ _y in closeSet G s x, a * H x ∂μ) +
              (∫⁻ y in closeSet G s x, b * H y ∂μ) ∂μ := by
      apply lintegral_mono
      intro x
      change (∫⁻ y in closeSet G s x, ρ x * ρ y ^ m ∂μ) ≤
        (∫⁻ _y in closeSet G s x, a * H x ∂μ) + (∫⁻ y in closeSet G s x, b * H y ∂μ)
      rw [← lintegral_add_left (measurable_const (a := a * H x))]
      exact lintegral_mono (hpt x)
    _ ≤ V * (∫⁻ x, a * H x ∂μ) + V * (∫⁻ x, b * H x ∂μ) := by
      rw [lintegral_add_left hmA, hflip _ (hHm.const_mul _)]
      exact add_le_add (hconst _ (hHm.const_mul _)) (hconst _ (hHm.const_mul _))
    _ = _ := by
      rw [lintegral_const_mul _ hHm, lintegral_const_mul _ hHm, ← mul_add, ← add_mul, hab, one_mul]

private theorem close_density_sq (G : Geometry) (s : ℝ) (μ : Measure Pos) [SFinite μ]
    (V : ℝ≥0∞) (hV : ∀ x, μ (closeSet G s x) ≤ V)
    {ρ : Pos → ℝ≥0∞} (hρ : Measurable ρ) (x : Pos) :
    (∫⁻ y in closeSet G s x, ρ y ∂μ) ^ (2 : ℕ) ≤
      V * (∫⁻ y in closeSet G s x, ρ y ^ (2 : ℕ) ∂μ) := by
  have hconj : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict (closeSet G s x)) hconj
    hρ.aemeasurable (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul,
    Measure.restrict_apply_univ] at h
  have h' := ENNReal.rpow_le_rpow
    (h.trans (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow (hV x) (by norm_num)) zero_le))
      (show (0 : ℝ) ≤ 2 by norm_num)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one, mul_comm] at h'
  exact_mod_cast h'


private theorem pair_close_mass (G : Geometry) (s : ℝ) (μ : Measure Pos) [SFinite μ]
    {ρ : Pos → ℝ≥0∞} (hρ : Measurable ρ) {V : ℝ≥0∞}
    (hV : ∀ x, μ (closeSet G s x) ≤ V) :
    let ν := μ.withDensity ρ
    (ν.prod ν) {p | rd G p.1 p.2 ≤ s} ≤ V * (∫⁻ x, ρ x ^ (2 : ℝ) ∂μ) := by
  dsimp only
  rw [Measure.prod_apply (measurable_closeRel G s)]
  have he (x : Pos) : Prod.mk x ⁻¹' {p : Pos × Pos | rd G p.1 p.2 ≤ s} =
      closeSet G s x := rfl
  simp_rw [he]
  have hm (x : Pos) : (μ.withDensity ρ) (closeSet G s x) =
      ∫⁻ y in closeSet G s x, ρ y ∂μ := withDensity_apply _ (measurable_closeSet G s x)
  have hm' : Measurable (fun x => ∫⁻ y in closeSet G s x, ρ y ∂μ) :=
    measurable_close_integral G s μ (hρ.comp measurable_snd)
  simp_rw [hm]
  rw [lintegral_withDensity_eq_lintegral_mul _ hρ hm']
  have hz := close_young G s μ V hV hρ (m := 1) (by norm_num)
  simp only [ENNReal.rpow_one, one_add_one_eq_two] at hz
  refine Eq.trans_le (lintegral_congr fun x => ?_) hz
  exact (lintegral_const_mul _ hρ).symm

private theorem triple_close_mass (G : Geometry) (s : ℝ) (μ : Measure Pos) [SFinite μ]
    {ρ : Pos → ℝ≥0∞} (hρ : Measurable ρ) {V : ℝ≥0∞}
    (hV : ∀ x, μ (closeSet G s x) ≤ V) :
    let ν := μ.withDensity ρ
    (ν.prod (ν.prod ν)) {p | rd G p.1 p.2.1 ≤ s ∧ rd G p.1 p.2.2 ≤ s} ≤
      V ^ (2 : ℕ) * (∫⁻ x, ρ x ^ (3 : ℝ) ∂μ) := by
  dsimp only
  have hR : MeasurableSet {p : Pos × (Pos × Pos) | rd G p.1 p.2.1 ≤ s ∧ rd G p.1 p.2.2 ≤ s} :=
    ((measurable_closeRel G s).preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).inter
      ((measurable_closeRel G s).preimage (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  rw [Measure.prod_apply hR]
  have he (x : Pos) : Prod.mk x ⁻¹' {p : Pos × (Pos × Pos) |
        rd G p.1 p.2.1 ≤ s ∧ rd G p.1 p.2.2 ≤ s} = closeSet G s x ×ˢ closeSet G s x := rfl
  simp_rw [he, Measure.prod_prod, ← pow_two]
  have hm (x : Pos) : (μ.withDensity ρ) (closeSet G s x) =
      ∫⁻ y in closeSet G s x, ρ y ∂μ := withDensity_apply _ (measurable_closeSet G s x)
  have hm' : Measurable (fun x => ∫⁻ y in closeSet G s x, ρ y ∂μ) :=
    measurable_close_integral G s μ (hρ.comp measurable_snd)
  simp_rw [hm]
  rw [lintegral_withDensity_eq_lintegral_mul _ hρ (hm'.pow_const _)]
  have hYoung := close_young G s μ V hV hρ (m := 2) (by norm_num)
  rw [show (2 : ℝ) + 1 = 3 by norm_num] at hYoung
  simp only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast] at hYoung
  calc
    _ ≤ ∫⁻ x, V * (∫⁻ y in closeSet G s x, ρ x * ρ y ^ (2 : ℕ) ∂μ) ∂μ := by
      apply lintegral_mono
      intro x
      change ρ x * (∫⁻ y in closeSet G s x, ρ y ∂μ)^2 ≤
        V * (∫⁻ y in closeSet G s x, ρ x * ρ y^2 ∂μ)
      have hpow : Measurable (fun y => ρ y ^ (2 : ℕ)) := hρ.pow_const _
      rw [lintegral_const_mul _ hpow, ← mul_left_comm]
      exact mul_le_mul_of_nonneg_left (close_density_sq G s μ V hV hρ x) zero_le
    _ ≤ _ := by
      have hmYoung : Measurable (fun x => ∫⁻ y in closeSet G s x, ρ x * ρ y ^ (2 : ℕ) ∂μ) :=
        measurable_close_integral G s μ
          ((hρ.comp measurable_fst).mul ((hρ.comp measurable_snd).pow_const (2 : ℕ)))
      rw [lintegral_const_mul _ hmYoung, pow_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left hYoung zero_le

private theorem fin2_prod {X : Type*} [MeasurableSpace X] (ν : Measure X) [SigmaFinite ν] :
    MeasurePreserving (fun z : Fin 2 → X => (z 0, z 1))
      (Measure.pi fun _ => ν) (ν.prod ν) := measurePreserving_piFinTwo _

private theorem fin3_prod {X : Type*} [MeasurableSpace X] (ν : Measure X) [SigmaFinite ν] :
    MeasurePreserving (fun z : Fin 3 → X => (z 0, (z 1, z 2)))
      (Measure.pi fun _ => ν) (ν.prod (ν.prod ν)) := by
  have h := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => ν) (0 : Fin 3)
  have hh := (MeasurePreserving.id ν).prod (fin2_prod ν)
  convert hh.comp h using 1
  rfl


private theorem finite_union_le {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) (E : ι → Set X) (B : ℝ≥0∞) (h : ∀ i, μ (E i) ≤ B) :
    μ (⋃ i, E i) ≤ (Fintype.card ι : ℝ≥0∞) * B := by
  classical
  exact (measure_iUnion_le E).trans (by
    rw [tsum_fintype]
    simpa [nsmul_eq_mul] using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h i))

private theorem position_pi {f : Phase → ℝ} (hμ : IsProbabilityMeasure (initialMeasure f))
    (N : ℕ) : MeasurePreserving (fun z : Config N => fun i => (z i).1)
      (Measure.pi fun _ => initialMeasure f)
      (Measure.pi fun _ => marginalX (initialMeasure f)) := by
  letI := hμ
  have h : MeasurePreserving Prod.fst (initialMeasure f) (marginalX (initialMeasure f)) :=
    ⟨measurable_fst, rfl⟩
  letI : IsProbabilityMeasure (marginalX (initialMeasure f)) := (Measure.isProbabilityMeasure_map_iff h.measurable.aemeasurable).2 hμ
  exact measurePreserving_pi _ _ (fun _ => h)

/-- Initial matching on two distinct edges incident to a common vertex. The exact
six powers of the radius follow from the L3 norm, not an L-infinity hypothesis. -/
theorem initial_matching (α Mα Λ : ℝ) (hα : 0 < α) : ∃ C : ℝ, ∃ N0 : ℕ,
    ∀ D : ExitData I, D.α = α → D.Mα = Mα → D.Λ = Λ → N0 ≤ D.N →
      D.ν {u | BadM I.geom D.N u.1} ≤
        ENNReal.ofReal (C * (D.N : ℝ) ^ 3 * Rr D.N ^ 6) := by
  obtain ⟨C, hC, hLp⟩ := initial_position_lp α Mα Λ 3 hα (by norm_num)
  let V := 8 * volume (Metric.ball (0 : Pos) 1)
  have hVfin : V ≠ ⊤ := (ENNReal.mul_lt_top (by simp) (MeasureTheory.measure_ball_lt_top)).ne
  let B := V ^ (2 : ℕ) * C
  have hBfin : B ≠ ⊤ :=
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top hVfin.lt_top) hC.lt_top).ne
  refine ⟨B.toReal, 1, fun D hα' hM' hΛ' hN => ?_⟩
  have hf : IsInitialDensity I.geom α Mα Λ D.fIn := by simpa [hα', hM', hΛ'] using D.hf
  obtain ⟨ρ, hρ, hρG, hden, hρp⟩ := hLp _ _ hf
  let μ := (volume : Measure Pos).restrict I.geom.cell
  let ν := marginalX (initialMeasure D.fIn)
  have hν : ν = μ.withDensity ρ := hden.trans (cell_density _ hρ hρG)
  haveI : IsProbabilityMeasure (initialMeasure D.fIn) := initialMeasure_isProb _ hf.2.2.2.2.1
  let hpos := position_pi (f := D.fIn) inferInstance D.N
  haveI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  let s := Rr D.N
  have hN' : (0 : ℝ) < D.N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D.N)
  have hs : 0 < s := Real.rpow_pos_of_pos hN' _
  let F : Set (Fin D.N → Pos) := {z | ∃ i j j', j ≠ i ∧ j' ≠ i ∧ j ≠ j' ∧
      rd I.geom (z i) (z j) ≤ s ∧ rd I.geom (z i) (z j') ≤ s}
  let L := Fin D.N × Fin D.N × Fin D.N
  let E (a : L) : Set (Fin D.N → Pos) := {z | a.2.1 ≠ a.1 ∧ a.2.2 ≠ a.1 ∧ a.2.1 ≠ a.2.2 ∧
        rd I.geom (z a.1) (z a.2.1) ≤ s ∧ rd I.geom (z a.1) (z a.2.2) ≤ s}
  have hF : F = ⋃ a, E a := by
    ext z
    constructor
    · rintro ⟨i,j,j',h⟩
      exact mem_iUnion.2 ⟨(i,j,j'), h⟩
    · intro hz
      obtain ⟨a,ha⟩ := mem_iUnion.1 hz
      exact ⟨a.1,a.2.1,a.2.2,ha⟩
  have hEm (a : L) : MeasurableSet (E a) := by
    by_cases h : a.2.1 ≠ a.1 ∧ a.2.2 ≠ a.1 ∧ a.2.1 ≠ a.2.2
    · have hm (j : Fin D.N) : Measurable (fun z : Fin D.N → Pos => (z a.1,z j)) :=
        (measurable_pi_apply a.1).prodMk (measurable_pi_apply j)
      exact (show E a = (fun z : Fin D.N → Pos => (z a.1,z a.2.1)) ⁻¹'
            {p : Pos × Pos | rd I.geom p.1 p.2 ≤ s} ∩
          (fun z : Fin D.N → Pos => (z a.1,z a.2.2)) ⁻¹'
            {p : Pos × Pos | rd I.geom p.1 p.2 ≤ s} by
        ext z; simp [E,h.1,h.2.1,h.2.2]).symm ▸
          (((measurable_closeRel I.geom s).preimage (hm _)).inter
            ((measurable_closeRel I.geom s).preimage (hm _)))
    · rw [show E a = ∅ by ext; simp [E]; tauto]
      exact MeasurableSet.empty
  have hFm : MeasurableSet F := hF.symm ▸ MeasurableSet.iUnion hEm
  have hmark : D.ν {u | BadM I.geom D.N u.1} ≤ (Measure.pi fun _ : Fin D.N => ν) F := by
    have hm : MeasurableSet {u : UH D.N | BadM I.geom D.N u.1} :=
      (measurableSet_BadM _ _).preimage measurable_fst
    have hh := nuH_event_le D hm (hFm.preimage hpos.measurable) (by
      rintro z Y B ⟨i,j,l,hji,hli,hjl,hj,hl⟩
      exact ⟨i,j,l,hji,hli,hjl, by rwa [rd_theta] at hj, by rwa [rd_theta] at hl⟩)
    rwa [← Measure.map_apply hpos.measurable hFm, hpos.map_eq] at hh
  have hEach (a : L) : (Measure.pi fun _ : Fin D.N => ν) (E a) ≤
      (V * ENNReal.ofReal s ^ (3 : ℕ)) ^ (2 : ℕ) * C := by
    by_cases ha : a.2.1 ≠ a.1 ∧ a.2.2 ≠ a.1 ∧ a.2.1 ≠ a.2.2
    · let e : Fin 3 ↪ Fin D.N := ⟨![a.1,a.2.1,a.2.2], by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [ha.1,ha.2.1,ha.2.2,Ne.symm ha.1,Ne.symm ha.2.1,Ne.symm ha.2.2]⟩
      have h := (fin3_prod ν).comp (initial_coord_map ν e)
      let U : Set (Pos × (Pos × Pos)) := {p | rd I.geom p.1 p.2.1 ≤ s ∧ rd I.geom p.1 p.2.2 ≤ s}
      have hU : MeasurableSet U :=
        ((measurable_closeRel I.geom s).preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).inter
          ((measurable_closeRel I.geom s).preimage (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
      have he : E a = (fun z : Fin D.N → Pos => (z (e 0), (z (e 1), z (e 2)))) ⁻¹' U := by
        ext z
        have h0 : e 0 = a.1 := rfl
        have h1 : e 1 = a.2.1 := rfl
        have h2 : e 2 = a.2.2 := rfl
        simp [E,U,h0,h1,h2,ha.1,ha.2.1,ha.2.2]
      change MeasurePreserving (fun z : Fin D.N → Pos => (z (e 0), (z (e 1), z (e 2)))) _ _ at h
      rw [he, ← Measure.map_apply h.measurable hU, h.map_eq, hν]
      refine (triple_close_mass I.geom s μ hρ (fun x => closeSet_volume_le _ x hs)).trans ?_
      exact mul_le_mul_of_nonneg_left ((lintegral_mono' Measure.restrict_le_self le_rfl).trans hρp) zero_le
    · have he : E a = ∅ := by ext; simp [E, not_and_or.mp ha]; tauto
      rw [he, measure_empty]
      exact zero_le
  refine hmark.trans ?_
  rw [hF]
  refine (finite_union_le _ E _ hEach).trans_eq ?_
  simp only [L, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  rw [mul_pow, ← pow_mul, show (3 : ℕ) * 2 = 6 by norm_num, ← ENNReal.ofReal_pow hs.le]
  have expB : (D.N : ℝ≥0∞) * ((D.N : ℝ≥0∞) * (D.N : ℝ≥0∞)) *
        (V^2 * ENNReal.ofReal (s^6) * C) =
      B * ENNReal.ofReal ((D.N : ℝ)^3 * s^6) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity : 0 ≤ (D.N : ℝ)),
      ENNReal.ofReal_natCast]
    dsimp [B]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  rw [expB]
  calc
    _ = ENNReal.ofReal B.toReal * ENNReal.ofReal ((D.N : ℝ)^3 * s^6) := by
      rw [ENNReal.ofReal_toReal hBfin]
    _ = _ := by rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]; congr 1; ring


private theorem Qf_cap (N : ℕ) [NeZero N] (r : ℝ) :
    Qf N r ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
  have hD := Dd_pos N
  unfold Qf
  calc
    _ ≤ Dd N ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hD (le_max_right _ _) (by norm_num)
    _ = _ := by
      unfold Dd
      have hN : (0 : ℝ) ≤ N := by positivity
      rw [← Real.rpow_mul hN]
      norm_num

private theorem Qf_self (N : ℕ) [NeZero N] :
    Qf N 0 = (N : ℝ) ^ (3 / 4 : ℝ) := by
  unfold Qf
  rw [max_eq_right (Dd_pos N).le]
  unfold Dd
  rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ N)]
  norm_num

private theorem initial_Q_mean (α Mα Λ : ℝ) (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (G : Geometry) (f : Phase → ℝ),
      IsInitialDensity G α Mα Λ f → ∀ (N : ℕ) [NeZero N] (x : Pos),
        (∫⁻ y, ENNReal.ofReal (Qf N (rd G x y)) ∂(marginalX (initialMeasure f))) ≤
          ENNReal.ofReal C := by
  obtain ⟨B, hB, hLp⟩ := initial_position_lp α Mα Λ 6 hα (by norm_num)
  let K := ∫⁻ z : Pos, ballE ((6 / 5) * near_exp) z
  have hK : K ≠ ⊤ := (ballE_lintegral_lt_top (by norm_num [near_exp])).ne
  let L := B ^ (1 / 6 : ℝ) * K ^ (1 / (6 / 5) : ℝ)
  have hL : L ≠ ⊤ := (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hB)
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hK)).ne
  refine ⟨(4 + L : ℝ≥0∞).toReal, ENNReal.toReal_nonneg, ?_⟩
  intro G f hf N _ x
  let ν := marginalX (initialMeasure f)
  let μ := (volume : Measure Pos).restrict G.cell
  obtain ⟨ρ, hρ, hρG, hden, hρp⟩ := hLp _ _ hf
  have hν : ν = μ.withDensity ρ := hden.trans (cell_density _ hρ hρG)
  haveI : IsProbabilityMeasure (initialMeasure f) := initialMeasure_isProb _ hf.2.2.2.2.1
  haveI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have hnear : Measurable (fun y => ENNReal.ofReal (nearK G x y)) :=
    ENNReal.measurable_ofReal.comp (measurable_nearK _ _)
  have hK' : (∫⁻ y, ENNReal.ofReal (nearK G x y) ^ (6 / 5 : ℝ) ∂μ) ≤ K := by
    cases G
    · calc
        _ ≤ ∫⁻ y : Pos, ENNReal.ofReal (nearK .whole x y) ^ (6 / 5 : ℝ) :=
          lintegral_mono' Measure.restrict_le_self le_rfl
        _ ≤ ∫⁻ y : Pos, ballE ((6 / 5) * near_exp) (x - y) :=
          lintegral_mono (nearK_pow_whole_le x)
        _ = _ := ballE_tile _ x
    · exact Ct_torus_le x
  have hmean : (∫⁻ y, ENNReal.ofReal (nearK G x y) ∂ν) ≤ L := by
    rw [hν, lintegral_withDensity_eq_lintegral_mul _ hρ hnear]
    have hc : (6 : ℝ).HolderConjugate (6 / 5) :=
      Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc hρ.aemeasurable hnear.aemeasurable).trans ?_
    exact mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hK' (by norm_num)) zero_le |>.trans
      (mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow
        ((lintegral_mono' Measure.restrict_le_self le_rfl).trans hρp) (by norm_num)) zero_le)
  have hAvoid : ∀ᵐ y ∂ν, x - y ∉ G.periods := by
    have hZ : {y : Pos | x - y ∈ G.periods}.Countable :=
      (periods_countable G).preimage sub_right_injective
    rw [ae_iff]
    have hz : ν {y : Pos | x - y ∈ G.periods} = 0 := by
      rw [hν]
      exact (withDensity_absolutelyContinuous μ ρ) ((Measure.restrict_le_self _) |> fun h =>
        le_antisymm (h.trans (hZ.measure_zero volume).le) zero_le)
    simpa only [not_not] using hz
  have hpt : ∀ᵐ y ∂ν, ENNReal.ofReal (Qf N (rd G x y)) ≤
      4 + ENNReal.ofReal (nearK G x y) := by
    filter_upwards [hAvoid] with y hy
    have hd : 0 < rd G x y := (isClosed_periods G).notMem_iff_infDist_pos
      ⟨0, Geometry.zero_mem_periods G⟩ |>.mp hy
    have hQ : Qf N (rd G x y) ≤ rd G x y ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hd (le_max_left _ _) (by norm_num)
    by_cases hs : rd G x y < 1 / 2
    · have hr : rd G x y ^ (-(2 : ℝ)) ≤ nearK G x y := by
        unfold nearK
        have hs' : dper G (x - y) < 1 / 2 := hs
        rw [if_pos hs']
        exact Real.rpow_le_rpow_of_exponent_ge hd (by linarith) (by norm_num [near_exp])
      exact (ENNReal.ofReal_le_ofReal (hQ.trans hr)).trans le_add_self
    · have h4 : rd G x y ^ (-(2 : ℝ)) ≤ 4 := by
        refine (Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2)
          (le_of_not_gt hs) (by norm_num : -(2 : ℝ) ≤ 0)).trans_eq ?_
        norm_num [Real.rpow_neg (show 0 ≤ (1 / 2 : ℝ) by norm_num), Real.rpow_two]
      exact (ENNReal.ofReal_le_ofReal (hQ.trans h4)).trans (by simpa using
        (le_self_add : (4 : ℝ≥0∞) ≤ 4 + ENNReal.ofReal (nearK G x y)))
  rw [ENNReal.ofReal_toReal (ENNReal.add_lt_top.mpr ⟨by simp, hL.lt_top⟩).ne]
  calc
    _ ≤ ∫⁻ y : Pos, 4 + ENNReal.ofReal (nearK G x y) ∂ν := lintegral_mono_ae hpt
    _ ≤ _ := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      exact add_le_add_right hmean _


private theorem lintegral_centered_prod (μ : Measure Phase) [IsProbabilityMeasure μ]
    {n : ℕ} (i : Fin (n + 1)) {F : Phase → Phase → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    (∫⁻ z, ∏ j : Fin (n + 1), F (z i) (z j) ∂(Measure.pi fun _ : Fin (n + 1) => μ)) =
      ∫⁻ x, F x x * (∫⁻ y, F x y ∂μ)^n ∂μ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Phase) i
  let f (z : Fin (n + 1) → Phase) := ∏ j : Fin (n + 1), F (z i) (z j)
  have hf : Measurable f := by
    dsimp [f]
    apply Finset.measurable_prod
    intro j _
    exact hF.comp (f := fun z : Fin (n+1) → Phase => (z i,z j))
      ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  have hp : MeasurePreserving e (Measure.pi fun _ : Fin (n + 1) => μ)
      (μ.prod (Measure.pi fun _ : Fin n => μ)) := measurePreserving_piFinSuccAbove _ _
  change (∫⁻ z, f z ∂_) = _
  rw [← hp.symm.lintegral_comp hf]
  have hm := hf.comp e.symm.measurable
  change (∫⁻ a, (f ∘ e.symm) a ∂(μ.prod (Measure.pi fun _ : Fin n => μ))) = _
  rw [lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr
  intro x
  have hprod (w : Fin n → Phase) : f (e.symm (x,w)) = F x x * ∏ j : Fin n, F x (w j) := by
    dsimp only [f]
    rw [i.prod_univ_succAbove]
    simp [e]
  simp_rw [Function.comp_apply, hprod]
  have hFx : Measurable (fun y => F x y) := hF.comp (measurable_const.prodMk measurable_id)
  have hm : Measurable (fun y : Fin n → Phase => ∏ j, F x (y j)) :=
    Finset.measurable_prod _ fun j _ => hFx.comp (measurable_pi_apply j)
  rw [lintegral_const_mul _ hm, lintegral_pi_prod_const μ _ hFx]

private theorem exp_le_one_add_two_mul {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    Real.exp u ≤ 1 + 2 * u := by
  have h := Real.exp_bound' h0 h1 (n := 2) (by norm_num)
  norm_num [Finset.sum_range_succ] at h
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]

private theorem row_tail_one (G : Geometry) {f : Phase → ℝ}
    (hprob : IsProbabilityMeasure (initialMeasure f)) (N : ℕ) [NeZero N] (i : Fin N)
    (C A : ℝ) (hC : 0 ≤ C) (hA : 2 * C + 1 ≤ A)
    (hμ : ∀ x : Pos, (∫⁻ y, ENNReal.ofReal (Qf N (rd G x y)) ∂(marginalX (initialMeasure f))) ≤
      ENNReal.ofReal C) :
    (Measure.pi fun _ : Fin N => initialMeasure f) {z | A ≤ Qi G N z i} ≤
      ENNReal.ofReal (120 * Real.exp 1 * (N : ℝ) ^ (-(5 / 4 : ℝ))) := by
  let μ := initialMeasure f
  letI : IsProbabilityMeasure μ := hprob
  let a := (N : ℝ) ^ (-(3 / 4 : ℝ))
  let u := (N : ℝ) ^ (1 / 4 : ℝ)
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have ha : 0 < a := Real.rpow_pos_of_pos hn _
  have hu : 0 < u := Real.rpow_pos_of_pos hn _
  have haN : a * N = u := by
    dsimp [a,u]
    conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hn]
    norm_num
  have haQ : a * (N : ℝ) ^ (3 / 4 : ℝ) = 1 := by
    dsimp [a]
    rw [← Real.rpow_add hn]
    norm_num
  let F (x y : Phase) := ENNReal.ofReal (Real.exp (a * Qf N (rd G x.1 y.1)))
  have hF : Measurable (Function.uncurry F) := by
    have hR : Measurable (fun z : Phase × Phase => rd G z.1.1 z.2.1) :=
      (rd_continuous G).measurable.comp (f := fun z : Phase × Phase => (z.1.1,z.2.1))
        ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((((Qf_continuous N).measurable).comp hR).const_mul _))
  have hFx (x : Phase) : (∫⁻ y, F x y ∂μ) ≤ ENNReal.ofReal (Real.exp (2 * a * C)) := by
    have hrd : Measurable (fun y : Pos => rd G x.1 y) :=
      (rd_continuous G).measurable.comp (f := fun y : Pos => (x.1,y))
        (measurable_const.prodMk measurable_id)
    have hR : Measurable (fun y : Pos => ENNReal.ofReal (Qf N (rd G x.1 y))) :=
      ENNReal.measurable_ofReal.comp ((Qf_continuous N).measurable.comp hrd)
    have hμ' : (∫⁻ y : Phase, ENNReal.ofReal (Qf N (rd G x.1 y.1)) ∂μ) ≤ ENNReal.ofReal C := by
      let g (y : Pos) := ENNReal.ofReal (Qf N (rd G x.1 y))
      change (∫⁻ y : Phase, g y.1 ∂μ) ≤ _
      have he : (∫⁻ y : Pos, g y ∂(μ.map Prod.fst)) = ∫⁻ y : Phase, g y.1 ∂μ :=
        lintegral_map (μ := μ) (g := @Prod.fst Pos Pos) (f := g) hR measurable_fst
      exact he.symm.trans_le (hμ x.1)
    have hpt (y : Phase) : F x y ≤ 1 + ENNReal.ofReal (2 * a) * ENNReal.ofReal (Qf N (rd G x.1 y.1)) := by
      have hb := mul_le_mul_of_nonneg_left (Qf_cap N (rd G x.1 y.1)) ha.le
      rw [haQ] at hb
      have hc := Qf_nonneg N (rd G x.1 y.1)
      have he := exp_le_one_add_two_mul (mul_nonneg ha.le hc) hb
      refine (ENNReal.ofReal_le_ofReal he).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * a), ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add (by norm_num : 0 ≤ (1 : ℝ)) (mul_nonneg (by positivity : 0 ≤ 2*a) hc)]
      congr 1
      ring
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul _ (show Measurable (fun y : Phase => ENNReal.ofReal (Qf N (rd G x.1 y.1)))
        from hR.comp measurable_fst)]
    calc
      _ ≤ 1 + ENNReal.ofReal (2 * a) * ENNReal.ofReal C := by gcongr
      _ = ENNReal.ofReal (1 + 2 * a * C) := by
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * a), ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add (by norm_num : 0 ≤ (1 : ℝ)) (by positivity : 0 ≤ 2*a*C)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal ((le_of_eq (add_comm _ _)).trans (Real.add_one_le_exp _))
  have hd (x : Phase) : F x x = ENNReal.ofReal (Real.exp 1) := by
    simp only [F, rd_self, Qf_self, haQ]
  let M (z : Config N) := ENNReal.ofReal (Real.exp (u * Qi G N z i))
  have hm (z : Config N) : M z = ∏ j : Fin N, F (z i) (z j) := by
    dsimp [M, F, Qi]
    rw [← mul_assoc, show u * (N : ℝ)⁻¹ = a by rw [← haN]; field_simp, Finset.mul_sum,
      Real.exp_sum]
    classical
    generalize (Finset.univ : Finset (Fin N)) = s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj,
        ENNReal.ofReal_mul (Real.exp_pos _).le, ih]
  have hMm : Measurable M := by
    simp_rw [funext hm]
    exact Finset.measurable_prod _ fun j _ =>
      hF.comp (f := fun z : Config N => (z i,z j))
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  have hmgf : (∫⁻ z, M z ∂(Measure.pi fun _ : Fin N => μ)) ≤
      ENNReal.ofReal (Real.exp (1 + 2 * u * C)) := by
    simp_rw [hm]
    obtain ⟨n, hn'⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
    subst N
    rw [lintegral_centered_prod μ i hF]
    have hstep (x : Phase) :
        F x x * (∫⁻ y, F x y ∂μ) ^ n ≤ ENNReal.ofReal (Real.exp (1 + 2 * u * C)) := by
      rw [hd]
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left' (hFx x) _) zero_le).trans ?_
      rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.2
      rw [← haN, Nat.cast_succ]
      nlinarith [mul_nonneg ha.le hC]
    exact (lintegral_mono hstep).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  let b := ENNReal.ofReal (Real.exp (u * A))
  have hb0 : b ≠ 0 := by simp [b, ENNReal.ofReal_eq_zero, Real.exp_pos]
  have hbT : b ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsub : {z : Config N | A ≤ Qi G N z i} ⊆ {z | b ≤ M z} := fun z hz =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hz hu.le))
  let μN := Measure.pi fun _ : Fin N => μ
  have hMark : b * μN {z | A ≤ Qi G N z i} ≤ ENNReal.ofReal (Real.exp (1 + 2 * u * C)) :=
    (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans
      ((mul_meas_ge_le_lintegral hMm b).trans hmgf)
  have hexp : Real.exp (-u) ≤ 120 * (N : ℝ) ^ (-(5 / 4 : ℝ)) := by
    have hpow := Real.pow_div_factorial_le_exp u hu.le 5
    have hu5 : u ^ (5 : ℕ) = (N : ℝ) ^ (5 / 4 : ℝ) := by
      dsimp [u]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]
      norm_num
    have hv := inv_anti₀ (div_pos (pow_pos hu _) (by norm_num : (0 : ℝ) < ↑(Nat.factorial 5))) hpow
    rw [← Real.exp_neg, inv_div, hu5, div_eq_mul_inv, ← Real.rpow_neg hn.le] at hv
    norm_num [div_eq_mul_inv] at hv ⊢
    exact hv
  calc
    _ = b⁻¹ * (b * μN {z | A ≤ Qi G N z i}) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hb0 hbT, one_mul]
    _ ≤ b⁻¹ * ENNReal.ofReal (Real.exp (1 + 2 * u * C)) := mul_le_mul_of_nonneg_left hMark zero_le
    _ = ENNReal.ofReal (Real.exp (1 + 2 * u * C - u * A)) := by
      dsimp [b]
      rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring
    _ ≤ ENNReal.ofReal (Real.exp 1 * Real.exp (-u)) := by
      rw [← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith [mul_nonneg hu.le (sub_nonneg.mpr hA)]))
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_left hexp (Real.exp_pos 1).le])


private theorem pair_close_pi (G : Geometry) (s : ℝ) (hs : 0 < s) (ν : Measure Pos)
    [IsProbabilityMeasure ν] {ρ : Pos → ℝ≥0∞} (hρ : Measurable ρ)
    (hν : ν = ((volume : Measure Pos).restrict G.cell).withDensity ρ)
    {C : ℝ≥0∞} (hC : (∫⁻ x : Pos, ρ x ^ (2 : ℝ)) ≤ C) {N : ℕ} (i j : Fin N) (hij : i ≠ j) :
    (Measure.pi fun _ : Fin N => ν) {z | rd G (z i) (z j) ≤ s} ≤
      (8 * volume (Metric.ball (0 : Pos) 1) * ENNReal.ofReal s ^ (3 : ℕ)) * C := by
  let e : Fin 2 ↪ Fin N := ⟨![i,j], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [hij,Ne.symm hij]⟩
  have h := (fin2_prod ν).comp (initial_coord_map ν e)
  change MeasurePreserving (fun z : Fin N → Pos => (z i,z j)) _ _ at h
  change (Measure.pi fun _ : Fin N => ν) ((fun z => (z i,z j)) ⁻¹'
    {p : Pos × Pos | rd G p.1 p.2 ≤ s}) ≤ _
  rw [← Measure.map_apply h.measurable (measurable_closeRel G s), h.map_eq, hν]
  refine (pair_close_mass G s _ hρ (fun x => closeSet_volume_le G x hs)).trans ?_
  exact mul_le_mul_of_nonneg_left ((lintegral_mono' Measure.restrict_le_self le_rfl).trans hC) zero_le

/-- Initial discard controlled by a row Chernoff estimate and the L2 density estimate
for close pairs. Neither estimate needs an L-infinity bound on the spatial density. -/
theorem initial_discard (α Mα Λ : ℝ) (hα : 0 < α) :
    ∃ A0m C : ℝ, ∃ N0 : ℕ, ∀ D : ExitData I, D.α = α → D.Mα = Mα → D.Λ = Λ →
      A0m ≤ D.A0 → N0 ≤ D.N →
        D.discMass ≤ ENNReal.ofReal (C * (D.N : ℝ) ^ (-(1 / 4 : ℝ))) := by
  obtain ⟨CQ, hCQ, hQ⟩ := initial_Q_mean α Mα Λ hα
  obtain ⟨Cρ, hCρ, hρL⟩ := initial_position_lp α Mα Λ 2 hα (by norm_num)
  let V := 8 * volume (Metric.ball (0 : Pos) 1)
  have hV : V ≠ ⊤ := (ENNReal.mul_lt_top (by simp) (MeasureTheory.measure_ball_lt_top)).ne
  let Cp := (V * Cρ).toReal
  have hCp : ENNReal.ofReal Cp = V * Cρ :=
    ENNReal.ofReal_toReal (ENNReal.mul_lt_top hV.lt_top hCρ.lt_top).ne
  refine ⟨2 * CQ + 1, Cp + 120 * Real.exp 1, 1, fun D hDα hDM hDΛ hA hN => ?_⟩
  have hf : IsInitialDensity I.geom α Mα Λ D.fIn := by simpa [hDα,hDM,hDΛ] using D.hf
  obtain ⟨ρ, hρ, hρG, hden, hρp⟩ := hρL _ _ hf
  let μ := initialMeasure D.fIn
  let ν := marginalX μ
  let μN := Measure.pi fun _ : Fin D.N => μ
  letI : IsProbabilityMeasure μ := initialMeasure_isProb _ hf.2.2.2.2.1
  haveI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have hν := hden.trans (cell_density _ hρ hρG)
  have hn : (0 : ℝ) < D.N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D.N)
  let s := Dd D.N ^ 2
  have hs : 0 < s := pow_pos (Dd_pos _) _
  let Q : Set (Config D.N) := {z | BadQ I.geom D.N D.A0 z}
  let R : Set (Config D.N) := {z | BadR I.geom D.N s z}
  have hQm : MeasurableSet Q := measurableSet_BadQ _ _ _
  have hRm : MeasurableSet R := measurableSet_BadR _ _ _
  have hmark : D.discMass ≤ μN (Q ∪ R) := by
    refine nuH_event_le D ((hQm.union hRm).preimage measurable_fst) (hQm.union hRm) ?_
    intro z Y B hz
    have hqi (i) : Qi I.geom D.N (thetaInit I D.N z Y B) i = Qi I.geom D.N z i := by
      simp only [Qi, rd_theta]
    rcases hz with ⟨i,hi⟩ | ⟨i,j,hn,hr⟩
    · exact Or.inl ⟨i, by rwa [hqi] at hi⟩
    · exact Or.inr ⟨i,j,hn, by rwa [rd_theta] at hr⟩
  let Cq := 120 * Real.exp 1
  have hCq : 0 ≤ Cq := by dsimp [Cq]; positivity
  have hQ' : μN Q ≤ ENNReal.ofReal (Cq * (D.N : ℝ) ^ (-(1 / 4 : ℝ))) := by
    let E (i : Fin D.N) : Set (Config D.N) := {z | D.A0 ≤ Qi I.geom D.N z i}
    have he : Q = ⋃ i, E i := by ext z; simp [Q, E, BadQ]
    rw [he]
    refine (finite_union_le μN E _ (fun i => row_tail_one I.geom (initialMeasure_isProb _ hf.2.2.2.2.1) D.N i CQ D.A0 hCQ hA
      (hQ I.geom D.fIn hf D.N))).trans_eq ?_
    rw [Fintype.card_fin, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hn.le]
    congr 1
    have he : (D.N : ℝ) * (D.N : ℝ) ^ (-(5 / 4 : ℝ)) = (D.N : ℝ) ^ (-(1 / 4 : ℝ)) := by
      conv_lhs => lhs; rw [← Real.rpow_one (D.N : ℝ)]
      rw [← Real.rpow_add hn]
      norm_num
    rw [← he]
    ring
  have hR' : μN R ≤ ENNReal.ofReal (Cp * (D.N : ℝ) ^ (-(1 / 4 : ℝ))) := by
    let E (ij : Fin D.N × Fin D.N) : Set (Config D.N) :=
      {z | ij.1 ≠ ij.2 ∧ rd I.geom (z ij.1).1 (z ij.2).1 ≤ s}
    have he : R = ⋃ ij, E ij := by
      ext z
      constructor
      · rintro ⟨i,j,h⟩
        exact mem_iUnion.2 ⟨(i,j),h⟩
      · intro hz
        obtain ⟨ij,hij⟩ := mem_iUnion.1 hz
        exact ⟨ij.1,ij.2,hij⟩
    have he' (ij) : μN (E ij) ≤ V * ENNReal.ofReal s ^ (3 : ℕ) * Cρ := by
      by_cases h : ij.1 = ij.2
      · rw [show E ij = ∅ by ext; simp [E,h], measure_empty]
        exact zero_le
      · let P : Set (Fin D.N → Pos) := {z | rd I.geom (z ij.1) (z ij.2) ≤ s}
        have hp : MeasurableSet P := by
          have hm : Measurable (fun z : Fin D.N → Pos => (z ij.1,z ij.2)) :=
            (measurable_pi_apply _).prodMk (measurable_pi_apply _)
          exact (measurable_closeRel I.geom s).preimage
            (f := fun z : Fin D.N → Pos => (z ij.1,z ij.2)) hm
        have hmap := position_pi (f := D.fIn) (initialMeasure_isProb _ hf.2.2.2.2.1) D.N
        have hE : E ij = (fun z : Config D.N => fun i => (z i).1) ⁻¹' P := by
          ext z; simp [E,P,h]
        rw [hE, ← Measure.map_apply hmap.measurable hp, hmap.map_eq]
        exact pair_close_pi _ _ hs ν hρ hν hρp _ _ h
    rw [he]
    refine (finite_union_le μN E _ he').trans_eq ?_
    have hsc : (D.N : ℝ) * D.N * s ^ 3 = (D.N : ℝ) ^ (-(1 / 4 : ℝ)) := by
      dsimp [s, Dd]
      rw [← pow_mul, show (2 : ℕ) * 3 = 6 by norm_num, ← pow_two (D.N : ℝ)]
      conv_lhs => lhs; rw [← Real.rpow_natCast]
      conv_lhs => rhs; rw [← Real.rpow_natCast]
      rw [← Real.rpow_mul hn.le, ← Real.rpow_add hn]
      norm_num
    simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    calc
      _ = (V * Cρ) * ((D.N : ℝ≥0∞) * D.N * ENNReal.ofReal s ^ (3 : ℕ)) := by ac_rfl
      _ = _ := by
        have hco : (D.N : ℝ≥0∞) = ENNReal.ofReal (D.N : ℝ) := (ENNReal.ofReal_natCast _).symm
        rw [← hCp, ← ENNReal.ofReal_pow hs.le, hco, ← ENNReal.ofReal_mul hn.le,
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ (D.N : ℝ) * D.N), hsc,
          ← ENNReal.ofReal_mul (show 0 ≤ Cp from ENNReal.toReal_nonneg)]
  refine (hmark.trans (measure_union_le _ _)).trans ((add_le_add hQ' hR').trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  dsimp [Cq]
  ring


/-- Close-pair estimate for the untransformed product initial law. -/
theorem initial_phase_pair_probability (G : Geometry) (α Mα Λ : ℝ) (hα : 0 < α) :
    ∃ C : ℝ, ∀ (f : Phase → ℝ), IsInitialDensity G α Mα Λ f →
      ∀ (N : ℕ) (i j : Fin N), i ≠ j → ∀ s : ℝ, 0 < s →
        (Measure.pi fun _ : Fin N => initialMeasure f) {z | rd G (z i).1 (z j).1 ≤ s} ≤
          ENNReal.ofReal (C * s^3) := by
  obtain ⟨K,hK,hLp⟩ := initial_position_lp α Mα Λ 2 hα (by norm_num)
  let V := 8 * volume (Metric.ball (0 : Pos) 1)
  have hV : V < ⊤ := ENNReal.mul_lt_top (by simp) measure_ball_lt_top
  let C := (V*K).toReal
  have hC : ENNReal.ofReal C = V*K := ENNReal.ofReal_toReal (ENNReal.mul_lt_top hV hK.lt_top).ne
  refine ⟨C,fun f hf N i j hij s hs => ?_⟩
  obtain ⟨ρ,hρ,hρG,hden,hρp⟩ := hLp G f hf
  let ν := marginalX (initialMeasure f)
  have hν : ν = ((volume : Measure Pos).restrict G.cell).withDensity ρ :=
    hden.trans (cell_density G hρ hρG)
  have hprob := initialMeasure_isProb f hf.2.2.2.2.1
  letI : IsProbabilityMeasure (initialMeasure f) := hprob
  haveI : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  let E : Set (Fin N → Pos) := {z | rd G (z i) (z j) ≤ s}
  have hE : MeasurableSet E := (measurable_closeRel G s).preimage
    (f := fun z : Fin N → Pos => (z i,z j))
    ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  have hp := position_pi hprob N
  change (Measure.pi fun _ : Fin N => initialMeasure f)
    ((fun z : Config N => fun k => (z k).1) ⁻¹' E) ≤ _
  rw [← Measure.map_apply hp.measurable hE,hp.map_eq]
  refine (pair_close_pi G s hs ν hρ hν hρp i j hij).trans_eq ?_
  rw [ENNReal.ofReal_mul (show 0 ≤ C from ENNReal.toReal_nonneg), hC, ENNReal.ofReal_pow hs.le]
  change V * _ * K = _
  ac_rfl

end VPFPChaos.Stops

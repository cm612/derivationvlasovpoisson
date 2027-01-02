module

public import VPFPChaos.Tracking.H2.Close.FinB2
public import VPFPChaos.Tracking.H2.Close.FinM2
public import VPFPChaos.Tracking.H2.Close.AsmRate2
public import VPFPChaos.Tracking.H2.Close.DynTimeSum

/-!
# H2 closing, FinF0: the clamped integrand functional `trkH2f_Gen`

For a time-configuration family `H`, `trkH2f_Gen H q p` is the regularised Dynkin integrand
`1_{live} exp(-A) exp(α ext) H(q, R)`. It is jointly measurable, bounded, and additive in `H`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open CoulombCutoff MeasureTheory ProbabilityTheory Set Filter Classical
open scoped NNReal ENNReal Topology
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X2
open VPFPChaos.Dynkin
open VPFPChaos.Tracking.H2

/-- The clamped integrand functional. -/
noncomputable def trkH2f_Gen (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ) (E : ℝ → Pos → Pos)
    (n : ℕ) (hN0 : 0 < N) (hn : 0 < n) (ν : ℝ) (hν : 0 < ν) (Gfun : ℝ → Phase → Pos)
    (α t : ℝ) (k : ℕ) (u : ℝ → Phase → ℝ) (mfun : ℝ → ℝ)
    (H : ℝ → (Fin n → Phase) → ℝ) (q : ℝ) (p : Config n × Noise n) : ℝ :=
  if ENNReal.ofReal q < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν p then
    Real.exp (-(trkH2a_A φ m N b M0 T E n hN0 hn ν hν Gfun α t (trkH2f_cl t q) p)) *
      (Real.exp (α * trkH2_extPhi k u mfun t (trkH2f_cl t q)
          (trkH2a_R N n hN0 hn ν hν p (trkH2f_cl t q).toNNReal)) *
        H (trkH2f_cl t q) (trkH2a_R N n hN0 hn ν hν p (trkH2f_cl t q).toNNReal))
  else 0

/-- The killed integral, with the time clamped to `[0,t]`, is jointly measurable. -/
lemma trkH2f_A_joint {φ : Pos → ℝ} {m b M0 T : ℝ} {N n : ℕ} {E : ℝ → Pos → Pos}
    {ν t α : ℝ} {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (hφ : trkH2_Mollifier φ)
    (hN : 1 ≤ N) (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    (hN0 : 0 < N) (hn : 0 < n) (hν : 0 < ν) (hB : trkH2_Backward ν t E u Gfun)
    (ht : 0 < t) (htT : t ≤ T) (μ : Measure (Config n)) [IsFiniteMeasure μ]
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) :
    Measurable (fun x : ℝ × (Config n × Noise n) =>
      trkH2a_A φ m N b M0 T E n hN0 hn ν hν Gfun α t (trkH2f_cl t x.1) x.2) := by
  obtain ⟨Cc, hCc0, hcb⟩ := trkH2a_cQ_bound (m := m) (b := b) (M0 := M0) (T := T) (t := t)
    hφ hN hN0 hn hν hE hB ht htT α
  have hcm := trkH2a_cQ_measurable (m := m) (b := b) (M0 := M0) (T := T) (t := t)
    hφ hN hE hN0 hn hν hB ht htT α μ W hW
  have hA := trkH2c_meas_A (U := Config n) (N := n) (c := fun q p =>
      trkH2a_cQ φ m N b M0 T E n hN0 hn ν hν Gfun α t q p) (Cc := Cc) hCc0 hcm hcb
    (ζ := fun p => trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν p)
    (A := fun q p => trkH2a_A φ m N b M0 T E n hN0 hn ν hν Gfun α t (q : ℝ) p)
    (fun p q => rfl) (fun q => trkH2a_A_adapted (m := m) (b := b) (M0 := M0) (T := T) (t := t) hφ hN hE hN0 hn hν
      hB ht htT α μ W hW q)
  have hcomp : Measurable fun x : ℝ × (Config n × Noise n) =>
      ((trkH2f_cl t x.1).toNNReal, x.2) :=
    (measurable_real_toNNReal.comp ((trkH2f_cl_cont t).measurable.comp measurable_fst)).prodMk
      measurable_snd
  have heq : (fun x : ℝ × (Config n × Noise n) =>
      trkH2a_A φ m N b M0 T E n hN0 hn ν hν Gfun α t (trkH2f_cl t x.1) x.2)
      = (fun y : ℝ × (Config n × Noise n) =>
          trkH2a_A φ m N b M0 T E n hN0 hn ν hν Gfun α t (y.1.toNNReal : ℝ) y.2) ∘
        (fun x : ℝ × (Config n × Noise n) => (trkH2f_cl t x.1, x.2)) := by
    funext x
    simp only [Function.comp]
    rw [Real.coe_toNNReal _ (trkH2f_cl_mem ht.le x.1).1]
  rw [heq]
  exact hA.comp (((trkH2f_cl_cont t).measurable.comp measurable_fst).prodMk measurable_snd)

lemma trkH2f_u_cont {ν t : ℝ} {E : ℝ → Pos → Pos} {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos}
    (ht : 0 < t) (hB : trkH2_Backward ν t E u Gfun) :
    Continuous (fun y : ℝ × Phase => u (trkH2f_cl t y.1) y.2) := by
  have h : ContinuousOn (fun p : ℝ × Phase => u p.1 p.2) (Icc (0 : ℝ) t ×ˢ univ) :=
    hB.contDiffOn.continuousOn
  exact h.comp_continuous (((trkH2f_cl_cont t).comp continuous_fst).prodMk continuous_snd)
    (fun y => ⟨trkH2f_cl_mem ht.le y.1, mem_univ _⟩)

lemma trkH2f_R_cl_meas {n N : ℕ} {ν : ℝ} {t : ℝ} (hN0 : 0 < N) (hn : 0 < n) (hν : 0 < ν)
    (μ : Measure (Config n)) [IsFiniteMeasure μ] (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) :
    Measurable (fun x : ℝ × (Config n × Noise n) =>
      trkH2a_R N n hN0 hn ν hν x.2 (trkH2f_cl t x.1).toNNReal) := by
  have hρ : (0 : ℝ) < (N : ℝ) ^ (-4 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hN0) _
  have hR := trkH2a_R_joint (trkH2c_I N n hN0 hn ν hν) hρ μ W hW
  have hcomp : Measurable fun x : ℝ × (Config n × Noise n) =>
      ((trkH2f_cl t x.1).toNNReal, x.2) :=
    (measurable_real_toNNReal.comp ((trkH2f_cl_cont t).measurable.comp measurable_fst)).prodMk
      measurable_snd
  exact hR.comp hcomp

lemma trkH2f_ext_meas {φ : Pos → ℝ} {N n k : ℕ} {ν t : ℝ} {E : ℝ → Pos → Pos} {u : ℝ → Phase → ℝ}
    {Gfun : ℝ → Phase → Pos} (hN0 : 0 < N) (hn : 0 < n) (hν : 0 < ν) (mfun : ℝ → ℝ)
    (ht : 0 < t) (hB : trkH2_Backward ν t E u Gfun)
    (μ : Measure (Config n)) [IsFiniteMeasure μ] (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) :
    Measurable (fun x : ℝ × (Config n × Noise n) => trkH2_extPhi k u mfun t (trkH2f_cl t x.1)
      (trkH2a_R N n hN0 hn ν hν x.2 (trkH2f_cl t x.1).toNNReal)) := by
  have hu := trkH2f_u_cont ht hB
  have hR := trkH2f_R_cl_meas (t := t) hN0 hn hν μ W hW
  have hc : Measurable fun x : ℝ × (Config n × Noise n) => trkH2f_cl t x.1 :=
    (trkH2f_cl_cont t).measurable.comp measurable_fst
  unfold trkH2_extPhi
  refine Finset.measurable_sum _ fun j _ => ?_
  refine trkH2f_ite_meas _ ?_
  have hRj : Measurable fun x : ℝ × (Config n × Noise n) =>
      trkH2a_R N n hN0 hn ν hν x.2 (trkH2f_cl t x.1).toNNReal j :=
    (measurable_pi_apply j).comp hR
  have hv : Measurable fun x : ℝ × (Config n × Noise n) =>
      u (trkH2f_cl t x.1) (trkH2a_R N n hN0 hn ν hν x.2 (trkH2f_cl t x.1).toNNReal j) :=
    hu.measurable.comp (measurable_fst.prodMk hRj)
  exact hv.sub_const (mfun t)

/-- Joint measurability of the clamped integrand functional. -/
lemma trkH2f_Gen_meas {φ : Pos → ℝ} {m b M0 T : ℝ} {N n k : ℕ} {E : ℝ → Pos → Pos}
    {ν t α : ℝ} {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (hφ : trkH2_Mollifier φ)
    (hN : 1 ≤ N) (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    (hN0 : 0 < N) (hn : 0 < n) (hν : 0 < ν) (hB : trkH2_Backward ν t E u Gfun)
    (ht : 0 < t) (htT : t ≤ T) (mfun : ℝ → ℝ)
    (μ : Measure (Config n)) [IsFiniteMeasure μ] (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W)
    (H : ℝ → (Fin n → Phase) → ℝ)
    (hHm : Measurable (fun x : ℝ × (Fin n → Phase) => H (trkH2f_cl t x.1) x.2)) :
    Measurable (fun x : ℝ × (Config n × Noise n) =>
      trkH2f_Gen φ m N b M0 T E n hN0 hn ν hν Gfun α t k u mfun H x.1 x.2) := by
  have hρ : (0 : ℝ) < (N : ℝ) ^ (-4 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hN0) _
  have hζ := trkH2a_zeta_measurable (m := m) (b := b) (M0 := M0) (T := T) hφ hN hE
    (trkH2c_I N n hN0 hn ν hν) hρ μ W hW
  have hset : MeasurableSet {x : ℝ × (Config n × Noise n) |
      ENNReal.ofReal x.1 < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν x.2} :=
    measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_fst)
      (hζ.comp measurable_snd)
  have hA := trkH2f_A_joint (m := m) (b := b) (M0 := M0) (T := T) (t := t) (α := α) hφ hN hE hN0 hn hν hB
    ht htT μ W hW
  have hext := trkH2f_ext_meas (φ := φ) (N := N) (n := n) (k := k) (t := t) hN0 hn hν mfun ht hB μ W hW
  have hR := trkH2f_R_cl_meas (t := t) hN0 hn hν μ W hW
  have hc : Measurable fun x : ℝ × (Config n × Noise n) => trkH2f_cl t x.1 :=
    (trkH2f_cl_cont t).measurable.comp measurable_fst
  have hH' : Measurable fun x : ℝ × (Config n × Noise n) =>
      H (trkH2f_cl t x.1) (trkH2a_R N n hN0 hn ν hν x.2 (trkH2f_cl t x.1).toNNReal) :=
    hHm.comp (measurable_fst.prodMk hR)
  unfold trkH2f_Gen
  exact Measurable.ite hset
    ((Real.measurable_exp.comp hA.neg).mul
      ((Real.measurable_exp.comp (measurable_const.mul hext)).mul hH'))
    measurable_const

lemma trkH2f_cl_ofReal_le (t q : ℝ) : ENNReal.ofReal (trkH2f_cl t q) ≤ ENNReal.ofReal q := by
  rcases le_total q 0 with hq | hq
  · have h1 : trkH2f_cl t q = 0 := by
      unfold trkH2f_cl
      exact max_eq_left ((min_le_right t q).trans hq)
    rw [h1, ENNReal.ofReal_zero]
    exact zero_le
  · exact ENNReal.ofReal_le_ofReal (max_le hq (min_le_right _ _))

lemma trkH2f_A_bdd {φ : Pos → ℝ} {m b M0 T : ℝ} {N n : ℕ} {E : ℝ → Pos → Pos}
    {ν t α : ℝ} {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (hφ : trkH2_Mollifier φ)
    (hN : 1 ≤ N) (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    (hN0 : 0 < N) (hn : 0 < n) (hν : 0 < ν) (hB : trkH2_Backward ν t E u Gfun)
    (ht : 0 < t) (htT : t ≤ T) :
    ∃ C : ℝ, ∀ τ ∈ Icc (0 : ℝ) t, ∀ p : Config n × Noise n,
      |trkH2a_A φ m N b M0 T E n hN0 hn ν hν Gfun α t τ p| ≤ C := by
  obtain ⟨Cc, hCc0, hcb⟩ := trkH2a_cQ_bound (m := m) (b := b) (M0 := M0) (T := T) (t := t)
    hφ hN hN0 hn hν hE hB ht htT α
  refine ⟨Cc * t, fun τ hτ p => ?_⟩
  unfold trkH2a_A
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := τ)
    (f := fun x : ℝ => if live (trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν p) x then
      trkH2a_cQ φ m N b M0 T E n hN0 hn ν hν Gfun α t x.toNNReal p else 0) (C := Cc)
    (fun x _ => by
      split_ifs
      · rw [Real.norm_eq_abs]; exact hcb _ _
      · rw [norm_zero]; exact hCc0)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hτ.1] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left hτ.2 hCc0)

lemma trkH2f_ext_bdd {φ : Pos → ℝ} {N n k : ℕ} {ν t : ℝ} {E : ℝ → Pos → Pos}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (mfun : ℝ → ℝ) (hB : trkH2_Backward ν t E u Gfun) :
    ∃ C : ℝ, ∀ τ ∈ Icc (0 : ℝ) t, ∀ z : Fin n → Phase, |trkH2_extPhi k u mfun t τ z| ≤ C := by
  obtain ⟨Mu, hMu⟩ := hB.u_bounded
  refine ⟨n * (|Mu| + |mfun t|), fun τ hτ z => ?_⟩
  unfold trkH2_extPhi
  refine (trkH2f_abs_sum_le _ _ fun j => ?_)
  split_ifs
  · exact (abs_sub _ _).trans (add_le_add ((hMu τ hτ _).trans (le_abs_self _)) le_rfl)
  · simp only [abs_zero]
    positivity

/-- The clamped integrand functional is bounded, given a bound on the family on live points. -/
lemma trkH2f_Gen_bdd {φ : Pos → ℝ} {m b M0 T : ℝ} {N n k : ℕ} {E : ℝ → Pos → Pos}
    {ν t α : ℝ} {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (hφ : trkH2_Mollifier φ)
    (hN : 1 ≤ N) (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    (hN0 : 0 < N) (hn : 0 < n) (hν : 0 < ν) (hB : trkH2_Backward ν t E u Gfun)
    (ht : 0 < t) (htT : t ≤ T) (mfun : ℝ → ℝ) (H : ℝ → (Fin n → Phase) → ℝ)
    (hHb : ∃ CH : ℝ, ∀ r ∈ Icc (0 : ℝ) t, ∀ p : Config n × Noise n,
      ENNReal.ofReal r < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν p →
        |H r (trkH2a_R N n hN0 hn ν hν p r.toNNReal)| ≤ CH) :
    ∃ C : ℝ, ∀ q : ℝ, ∀ p : Config n × Noise n,
      |trkH2f_Gen φ m N b M0 T E n hN0 hn ν hν Gfun α t k u mfun H q p| ≤ C := by
  obtain ⟨CA, hCA⟩ := trkH2f_A_bdd (m := m) (b := b) (M0 := M0) (T := T) (α := α) hφ hN hE
    hN0 hn hν hB ht htT
  obtain ⟨CE, hCE⟩ := trkH2f_ext_bdd (φ := φ) (N := N) (n := n) (k := k) mfun hB
  obtain ⟨CH, hCH⟩ := hHb
  refine ⟨Real.exp CA * (Real.exp (|α| * CE) * max CH 0), fun q p => ?_⟩
  unfold trkH2f_Gen
  split_ifs with hlive
  · have hcl : trkH2f_cl t q ∈ Icc (0 : ℝ) t := trkH2f_cl_mem ht.le q
    have hlive' : ENNReal.ofReal (trkH2f_cl t q) <
        trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν p :=
      lt_of_le_of_lt (trkH2f_cl_ofReal_le t q) hlive
    have hHb' := hCH (trkH2f_cl t q) hcl p hlive'
    have hA := hCA _ hcl p
    have he := hCE _ hcl (trkH2a_R N n hN0 hn ν hν p (trkH2f_cl t q).toNNReal)
    have h1 : Real.exp (-(trkH2a_A φ m N b M0 T E n hN0 hn ν hν Gfun α t (trkH2f_cl t q) p))
        ≤ Real.exp CA :=
      Real.exp_le_exp.mpr ((neg_le_abs _).trans hA)
    have h2 : Real.exp (α * trkH2_extPhi k u mfun t (trkH2f_cl t q)
        (trkH2a_R N n hN0 hn ν hν p (trkH2f_cl t q).toNNReal)) ≤ Real.exp (|α| * CE) := by
      apply Real.exp_le_exp.mpr
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left he (abs_nonneg _)
    have h3 : |H (trkH2f_cl t q) (trkH2a_R N n hN0 hn ν hν p (trkH2f_cl t q).toNNReal)|
        ≤ max CH 0 := hHb'.trans (le_max_left _ _)
    rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul h1 (mul_le_mul h2 h3 (abs_nonneg _) (Real.exp_pos _).le) (by positivity)
      (Real.exp_pos _).le
  · rw [abs_zero]
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (le_max_right _ _))

/-- Additivity of the integrand functional in the family. -/
lemma trkH2f_Gen_add {φ : Pos → ℝ} {m b M0 T : ℝ} {N n k : ℕ} {E : ℝ → Pos → Pos}
    {ν t α : ℝ} {Gfun : ℝ → Phase → Pos} {u : ℝ → Phase → ℝ} (mfun : ℝ → ℝ) (hN0 : 0 < N)
    (hn : 0 < n) (hν : 0 < ν) (H1 H2 H3 : ℝ → (Fin n → Phase) → ℝ) (q : ℝ)
    (p : Config n × Noise n) :
    trkH2f_Gen φ m N b M0 T E n hN0 hn ν hν Gfun α t k u mfun
        (fun τ z => H1 τ z + H2 τ z + H3 τ z) q p
      = trkH2f_Gen φ m N b M0 T E n hN0 hn ν hν Gfun α t k u mfun H1 q p
        + trkH2f_Gen φ m N b M0 T E n hN0 hn ν hν Gfun α t k u mfun H2 q p
        + trkH2f_Gen φ m N b M0 T E n hN0 hn ν hν Gfun α t k u mfun H3 q p := by
  unfold trkH2f_Gen
  split_ifs
  · ring
  · ring

/-- On `[0,t]` the clamped functional is the unclamped expression. -/
lemma trkH2f_Gen_of_mem {φ : Pos → ℝ} {m b M0 T : ℝ} {N n k : ℕ} {E : ℝ → Pos → Pos}
    {ν t α : ℝ} {Gfun : ℝ → Phase → Pos} {u : ℝ → Phase → ℝ} (mfun : ℝ → ℝ) (hN0 : 0 < N)
    (hn : 0 < n) (hν : 0 < ν) (H : ℝ → (Fin n → Phase) → ℝ) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) t)
    (p : Config n × Noise n) :
    trkH2f_Gen φ m N b M0 T E n hN0 hn ν hν Gfun α t k u mfun H q p
      = if ENNReal.ofReal q < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν p then
          Real.exp (-(trkH2a_A φ m N b M0 T E n hN0 hn ν hν Gfun α t q p)) *
            (Real.exp (α * trkH2_extPhi k u mfun t q
                (trkH2a_R N n hN0 hn ν hν p q.toNNReal)) *
              H q (trkH2a_R N n hN0 hn ν hν p q.toNNReal))
        else 0 := by
  unfold trkH2f_Gen
  simp only [trkH2f_cl_eq hq]

end VPFPChaos.Tracking.H2.Close

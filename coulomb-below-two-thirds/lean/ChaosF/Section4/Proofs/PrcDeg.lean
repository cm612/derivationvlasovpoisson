module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section4.Proofs.PrcCovers
public import ChaosF.Section4.Proofs.TubeCount
public import ChaosF.Section4.Proofs.SpeedTail
public import ChaosF.Section4.Proofs.CappedTail
public import RepulsiveChaos.Step.Exterior.Row

/-! # Part F, Section 4: the near degrees of the slow labels (`S:prices`, P4)

`prc_degree`: outside a set of `C L^m p` labels the speeds are at most `L²` and the number of
near neighbours is at most `C L^m`.  The reference path of a label of speed at most `L²` is within
`C h²` of its free flight on the step (`prc_flow_err`, the field is bounded by the density
constant).  A near pair therefore meets, at some time of the step, the free flights of the two
labels within `20 d₊` (`prc_near_witness`); the tube count `tube_count_proof` with `r = d₊`
(`N h d₊² = 1`) bounds the number of such labels.  The fast labels are removed with
`speed_tail_proof`, and the three good events are combined with `prc_sg_inter`, `prc_sg_weaken`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Finset Classical
open ChaosF

/-- Intersection of two events, with the constants added (as `run_sg_inter`). -/
theorem prc_sg_inter {N : ℕ} {a C₁ C₂ : ℝ} {μ : Measure (Config N)} {G₁ G₂ : Set (Config N)}
    (h₁ : SampleGood a C₁ μ G₁) (h₂ : SampleGood a C₂ μ G₂) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    SampleGood a (C₁ + C₂) μ (G₁ ∩ G₂) := by
  refine ⟨h₁.1.inter h₂.1, ?_⟩
  rw [Set.compl_inter]
  refine (measure_union_le _ _).trans ?_
  refine (add_le_add h₁.2 h₂.2).trans ?_
  rw [← ENNReal.ofReal_add (mul_nonneg hC₁ (Real.exp_pos _).le) (mul_nonneg hC₂ (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- Passing to a smaller confidence (as `run_sg_weaken`). -/
theorem prc_sg_weaken {N : ℕ} {a b C : ℝ} {μ : Measure (Config N)} {G : Set (Config N)}
    (h : SampleGood b C μ G) (hab : a + 1 ≤ b) (hC : C ≤ Real.exp (likelihoodScale N)) :
    SampleGood a 1 μ G := by
  refine ⟨h.1, h.2.trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  have hp : 0 ≤ likelihoodScale N := by unfold likelihoodScale; positivity
  have h1 : C * Real.exp (-b * likelihoodScale N) ≤
      Real.exp (likelihoodScale N) * Real.exp (-b * likelihoodScale N) :=
    mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
  rw [one_mul]
  refine h1.trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith

/-- The Vlasov characteristic of a reference time `s` is within `C h²` of the free flight on a
step `[a,b]` of length at most `h`. -/
theorem prc_flow_err {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {a b h : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) (hlen : b - a ≤ h) (hh : 0 ≤ h)
    {s : ℝ} (hs : s ∈ Icc a b) (z : Phase) :
    ∀ w ∈ Icc a b, ‖(φ w s z).1 - (z.1 + (w - s) • z.2)‖ ≤ Cf * h * h := by
  have hW : ∀ x ∈ Icc a b, x ∈ paddedWindow T pad := by
    intro x hx
    rw [paddedWindow, Set.mem_Ioo]
    exact ⟨by linarith [hx.1, hf.pad_pos], by linarith [hx.2, hf.T_pos, hf.pad_pos]⟩
  have hsW : s ∈ paddedWindow T pad := hW s hs
  have hd : ∀ x ∈ Icc a b, HasDerivAt (fun u => φ u s z)
      ((φ x s z).2, RepulsiveChaos.E f x (φ x s z).1) x :=
    fun x hx => hφ.deriv s hsW x (hW x hx) z
  have hV : ∀ x ∈ Icc a b, HasDerivWithinAt (fun u => (φ u s z).2)
      (RepulsiveChaos.E f x (φ x s z).1) (Icc a b) x := by
    intro x hx
    have h1 := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt x (hd x hx)
    exact h1.hasDerivWithinAt
  have hVb : ∀ x ∈ Icc a b, ‖(φ x s z).2 - (φ s s z).2‖ ≤ Cf * ‖x - s‖ := fun x hx =>
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun u => (φ u s z).2)
      (f' := fun y => RepulsiveChaos.E f y (φ y s z).1) (C := Cf) hV
      (fun y hy => dns_E_norm_le hf (hW y hy) _)
      (convex_Icc a b) hs hx
  have hGb : ∀ x ∈ Icc a b, ‖(φ x s z).2 - z.2‖ ≤ Cf * h := by
    intro x hx
    have h1 := hVb x hx
    rw [hφ.self s hsW z] at h1
    have hxs : ‖x - s‖ ≤ h := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hx.1, hx.2, hs.1, hs.2]
    exact h1.trans (mul_le_mul_of_nonneg_left hxs hf.C_pos.le)
  have hG : ∀ x ∈ Icc a b, HasDerivWithinAt (fun u => (φ u s z).1 - (z.1 + (u - s) • z.2))
      ((φ x s z).2 - z.2) (Icc a b) x := by
    intro x hx
    have h1 : HasDerivAt (fun u => (φ u s z).1) (φ x s z).2 x := by
      have := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt x (hd x hx)
      exact this
    have h2 : HasDerivAt (fun u : ℝ => z.1 + (u - s) • z.2) z.2 x := by
      have := (((hasDerivAt_id x).sub_const s).smul_const z.2).const_add z.1
      simpa using this
    exact (h1.sub h2).hasDerivWithinAt
  have hm : ∀ w ∈ Icc a b, ‖((φ w s z).1 - (z.1 + (w - s) • z.2)) -
      ((φ s s z).1 - (z.1 + (s - s) • z.2))‖ ≤ Cf * h * ‖w - s‖ := fun w hw =>
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hG hGb (convex_Icc a b) hs hw
  have hGs : (φ s s z).1 - (z.1 + (s - s) • z.2) = 0 := by
    rw [hφ.self s hsW z]; simp
  intro w hw
  have h1 := hm w hw
  rw [hGs, sub_zero] at h1
  have hws : ‖w - s‖ ≤ h := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hw.1, hw.2, hs.1, hs.2]
  exact h1.trans (mul_le_mul_of_nonneg_left hws (mul_nonneg hf.C_pos.le hh))

/-- A near pair has, at some time of its step, distance below `2 d₊`. -/
theorem prc_near_witness {N : ℕ} (I : Step N) (E : Env) (back : Bool) (z z' : Phase)
    (hn : I.near E back z z') (hab : I.a ≤ I.b) (hdp : 0 < dPlus I.h N) :
    ∃ u ∈ Icc I.a I.b, ‖(I.path E back u z).1 - (I.path E back u z').1‖ < 2 * dPlus I.h N := by
  unfold Step.near at hn
  unfold Step.pr at hn
  have hne : ((fun u => max (E.ε N) ‖(I.path E back u z).1 - (I.path E back u z').1‖) ''
      Icc I.a I.b).Nonempty := (Set.nonempty_Icc.2 hab).image _
  have hlt := exists_lt_of_csInf_lt hne (show _ < 2 * dPlus I.h N by linarith)
  obtain ⟨_, ⟨u, hu, rfl⟩, hlt2⟩ := hlt
  exact ⟨u, hu, lt_of_le_of_lt (le_max_right _ _) hlt2⟩

/-- Triangle inequality for the four points of a near pair. -/
theorem prc_tri4 {V : Type*} [NormedAddCommGroup V] (A B P Q : V) :
    ‖P - Q‖ ≤ ‖A - B‖ + ‖A - P‖ + ‖B - Q‖ := by
  have h : P - Q = (A - B) - (A - P) + (B - Q) := by abel
  have h1 := norm_add_le ((A - B) - (A - P)) (B - Q)
  have h2 := norm_sub_le (A - B) (A - P)
  rw [h]
  linarith

/-- The scale exponents of the three pairs of step scales. -/
theorem prc_scales_exp {N : ℕ} (I : Step N) (hS : I.Scales) :
    ∃ x : ℝ, I.h = (N : ℝ) ^ x ∧ -(27 / 100 : ℝ) ≤ x ∧ x ≤ -(21 / 100 : ℝ) := by
  unfold Step.Scales Step.Inner at hS
  rcases hS with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · refine ⟨((-260880 : ℤ) : ℝ) * eta, ?_, ?_, ?_⟩
    · rw [h1]; rfl
    · norm_num [eta]
    · norm_num [eta]
  · refine ⟨((-219583 : ℤ) : ℝ) * eta, ?_, ?_, ?_⟩
    · rw [h1]; rfl
    · norm_num [eta]
    · norm_num [eta]
  · refine ⟨((-233783 : ℤ) : ℝ) * eta, ?_, ?_, ?_⟩
    · rw [h1]; rfl
    · norm_num [eta]
    · norm_num [eta]

/-- Numerical facts for the scales `h = N^x` with `x` in the range of the step scales. -/
theorem prc_scale_facts {Cf : ℝ} (hCf : 0 < Cf) : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ x : ℝ,
    -(27 / 100 : ℝ) ≤ x → x ≤ -(21 / 100 : ℝ) →
    (N : ℝ) ^ (-1 : ℝ) ≤ dPlus ((N : ℝ) ^ x) N ∧ dPlus ((N : ℝ) ^ x) N ≤ (N : ℝ) ^ x ∧
    Cf * ((N : ℝ) ^ x) ^ 2 ≤ 9 * dPlus ((N : ℝ) ^ x) N ∧
    (N : ℝ) * (N : ℝ) ^ x * dPlus ((N : ℝ) ^ x) N ^ 2 = 1 ∧ (N : ℝ) ^ x ≤ 1 ∧
    0 < dPlus ((N : ℝ) ^ x) N := by
  have ht := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 40 by norm_num)).comp
    tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 ht).2 (9 / Cf) (by positivity))
  refine ⟨max N₁ 1, fun N hN x hx1 hx2 => ?_⟩
  have hN1 : N₁ ≤ N := le_of_max_le_left hN
  have hN' : 1 ≤ N := le_of_max_le_right hN
  have hnpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN'
  have hc : (N : ℝ) ^ (-(1 / 40 : ℝ)) < 9 / Cf := hN₁ N hN1
  have hcapCf : Cf * (N : ℝ) ^ (-(1 / 40 : ℝ)) ≤ 9 := by
    calc Cf * (N : ℝ) ^ (-(1 / 40 : ℝ)) ≤ Cf * (9 / Cf) :=
          mul_le_mul_of_nonneg_left hc.le hCf.le
      _ = 9 := by field_simp
  have hn_x : (N : ℝ) * (N : ℝ) ^ x = (N : ℝ) ^ (1 + x) := by
    rw [Real.rpow_add hnpos, Real.rpow_one]
  have hd : dPlus ((N : ℝ) ^ x) N = (N : ℝ) ^ ((1 + x) * (-(1 / 2))) := by
    unfold dPlus
    rw [hn_x, ← Real.rpow_mul hnpos.le]
  have hsq : ∀ y : ℝ, ((N : ℝ) ^ y) ^ 2 = (N : ℝ) ^ (y * 2) := by
    intro y
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
    norm_num
  rw [hd]
  refine ⟨?_, ?_, ?_, ?_, ?_, Real.rpow_pos_of_pos hnpos _⟩
  · exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  · exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  · have hsplit : (N : ℝ) ^ (x * 2) =
        (N : ℝ) ^ ((5 * x + 1) / 2) * (N : ℝ) ^ ((1 + x) * (-(1 / 2))) := by
      rw [← Real.rpow_add hnpos]; congr 1; ring
    have he5 : (N : ℝ) ^ ((5 * x + 1) / 2) ≤ (N : ℝ) ^ (-(1 / 40 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    calc Cf * ((N : ℝ) ^ x) ^ 2
        = (Cf * (N : ℝ) ^ ((5 * x + 1) / 2)) * (N : ℝ) ^ ((1 + x) * (-(1 / 2))) := by
          rw [hsq, hsplit]; ring
      _ ≤ 9 * (N : ℝ) ^ ((1 + x) * (-(1 / 2))) :=
          mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left he5 hCf.le).trans hcapCf)
            (Real.rpow_nonneg hnpos.le _)
  · rw [hn_x, hsq]
    rw [← Real.rpow_add hnpos]
    rw [show (1 + x) + (1 + x) * (-(1 / 2)) * 2 = 0 by ring, Real.rpow_zero]
  · exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)

/-- Large `N`: the likelihood scale is at least `2`. -/
theorem prc_lik_large : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (2 : ℝ) ≤ likelihoodScale N := by
  have hy : (0 : ℝ) < 100315 * eta := by unfold eta; norm_num
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
    (((tendsto_rpow_atTop hy).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2)
  exact ⟨N₀, fun N hN => hN₀ N hN⟩

theorem prc_logScale_ge_one_deg {N : ℕ} (hN : 4 ≤ N) : 1 ≤ ChaosF.logScale N := by
  unfold ChaosF.logScale RepulsiveChaos.logScale
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  norm_num at this
  linarith

theorem prc_logScale_sq_le {N : ℕ} (hN : 4 ≤ N) : ChaosF.logScale N ^ 2 ≤ (N : ℝ) ^ 3 := by
  unfold ChaosF.logScale RepulsiveChaos.logScale
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have h0 : 0 ≤ 2 * (N : ℝ) := by positivity
  have hL0 : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by linarith)
  have hle : Real.log (2 * (N : ℝ)) ≤ 2 * (N : ℝ) := Real.log_le_self h0
  nlinarith [mul_le_mul hle hle hL0 h0, mul_nonneg (sq_nonneg (N : ℝ)) (by linarith : (0 : ℝ) ≤ (N : ℝ) - 4)]

/-- **Near degrees** (P4, `S:prices`): outside `C L^m p` labels the speeds are at most `L²` and the
near degrees are at most `C L^m`. -/
theorem prc_degree (T pad Cf cf a : ℝ) (ha : 0 < a) : PrcDegree T pad Cf cf a := by
  rcases lt_or_ge 0 Cf with hCf | hCf
  swap
  · exact ⟨1, one_pos, 0, 0, fun E hE _ => absurd hE.data.C_pos (not_lt.2 hCf)⟩
  rcases lt_or_ge 0 cf with hcf | hcf
  swap
  · exact ⟨1, one_pos, 0, 0, fun E hE _ => absurd hE.data.c_pos (not_lt.2 hcf)⟩
  obtain ⟨Ct, hCt, mt, Nt, hNt⟩ := tube_count_proof T pad Cf cf (a + 1) (by linarith)
  obtain ⟨Cs, hCs, Ns, hNs⟩ := speed_tail_proof T pad Cf cf (a + 1) (by linarith)
  obtain ⟨Nb, hNb⟩ := capped_phase_tail T pad Cf cf a hCf hcf ha
  obtain ⟨Nsc, hNsc⟩ := prc_scale_facts hCf
  obtain ⟨Np, hNp⟩ := prc_lik_large
  refine ⟨2 * (Ct + Cs), by positivity, mt,
    max (max (max Nt Ns) Nb) (max Nsc (max Np 4)), ?_⟩
  intro E hE hTE N hN hN2 I hI hIT back
  have h1 : Nt ≤ N := by omega
  have h2 : Ns ≤ N := by omega
  have h3 : Nb ≤ N := by omega
  have h4 : Nsc ≤ N := by omega
  have h5 : Np ≤ N := by omega
  have h6 : 4 ≤ N := by omega
  have hdat : BaseData T pad Cf cf E.f := by rw [← hTE]; exact hE.data
  have hflow : ReferenceFlow T pad E.f E.φ := by rw [← hTE]; exact hE.flow
  have hs : I.from' back ∈ Icc I.a I.b := by
    cases back <;> simp [Step.from', hIT.order]
  have hs0 : I.from' back ∈ Icc 0 T :=
    ⟨le_trans hIT.start hs.1, le_trans hs.2 hIT.stop⟩
  obtain ⟨x, hhx, hx1, hx2⟩ := prc_scales_exp I hI
  have hF := hNsc N h4 x hx1 hx2
  rw [← hhx] at hF
  obtain ⟨hA, hB, hC, hD, hhT, hdp⟩ := hF
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hh0 : 0 < I.h := by rw [hhx]; exact Real.rpow_pos_of_pos hNpos x
  have hLb : 1 ≤ ChaosF.logScale N := prc_logScale_ge_one_deg h6
  have hLsq : ChaosF.logScale N ^ 2 ≤ (N : ℝ) ^ 3 := prc_logScale_sq_le h6
  have hp2 : (2 : ℝ) ≤ likelihoodScale N := hNp N h5
  have hexp : (1 + 1 + 1 : ℝ) ≤ Real.exp (likelihoodScale N) := by
    linarith [Real.add_one_le_exp (likelihoodScale N)]
  obtain ⟨G₁, hG₁, hG₁P⟩ := hNt E.f hdat N h1 hN2 (I.from' back) hs0 I.h
    (dPlus I.h N) hA hB hhT
  obtain ⟨G₂, hG₂, hG₂P⟩ := hNs E.f hdat N h2 hN2 (I.from' back) hs0
  have hG₃ := hNb E.f hdat N h3 hN2 (I.from' back) hs0
  have hGall := prc_sg_inter (prc_sg_inter hG₁ hG₂ zero_le_one zero_le_one) hG₃
    (by norm_num) zero_le_one
  have hfin := prc_sg_weaken hGall le_rfl hexp
  refine ⟨(G₁ ∩ G₂) ∩ {Z : Config N | ∀ i, ‖Z i‖ ≤ (N : ℝ) ^ 3}, hfin, ?_⟩
  intro Z hZ
  obtain ⟨⟨hZ1, hZ2⟩, hZ3⟩ := hZ
  obtain ⟨Dt, hDtc, hDtP⟩ := hG₁P Z hZ1
  have hZ2' := hG₂P Z hZ2
  have hZ3' : ∀ i, ‖Z i‖ ≤ (N : ℝ) ^ 3 := hZ3
  obtain ⟨Fast, hFast⟩ : ∃ F : Finset (Fin N),
      F = Finset.univ.filter (fun i => ChaosF.logScale N ^ 2 < ‖(Z i).2‖) := ⟨_, rfl⟩
  have hFastMem : ∀ i, i ∈ Fast ↔ ChaosF.logScale N ^ 2 < ‖(Z i).2‖ := by
    intro i; rw [hFast]; simp
  have hFsum : ∑ i ∈ Fast, (1 + ‖(Z i).2‖) ≤ Cs * likelihoodScale N := by
    rw [hFast]; exact hZ2'
  have hp0 : 0 ≤ likelihoodScale N := by linarith
  have hLm0 : 0 ≤ ChaosF.logScale N ^ mt := pow_nonneg (by linarith) _
  have hLm : 1 ≤ ChaosF.logScale N ^ mt := one_le_pow₀ hLb
  refine ⟨Dt ∪ Fast, ?_, ?_, ?_⟩
  · have hUc : ((Dt ∪ Fast).card : ℝ) ≤ (Dt.card : ℝ) + (Fast.card : ℝ) := by
      exact_mod_cast Finset.card_union_le Dt Fast
    have hFc : (Fast.card : ℝ) ≤ Cs * likelihoodScale N := by
      calc (Fast.card : ℝ) = ∑ _i ∈ Fast, (1 : ℝ) := by simp
        _ ≤ ∑ i ∈ Fast, (1 + ‖(Z i).2‖) :=
          sum_le_sum fun i _ => by linarith [norm_nonneg (Z i).2]
        _ ≤ Cs * likelihoodScale N := hFsum
    have hCsp : Cs * likelihoodScale N ≤ Cs * ChaosF.logScale N ^ mt * likelihoodScale N := by
      have := mul_le_mul_of_nonneg_left hLm (mul_nonneg hCs.le hp0)
      linarith
    have hCtp : 0 ≤ Ct * ChaosF.logScale N ^ mt * likelihoodScale N :=
      mul_nonneg (mul_nonneg hCt.le hLm0) hp0
    have hCsp' : 0 ≤ Cs * ChaosF.logScale N ^ mt * likelihoodScale N :=
      mul_nonneg (mul_nonneg hCs.le hLm0) hp0
    have hsplit2 : 2 * (Ct + Cs) * ChaosF.logScale N ^ mt * likelihoodScale N =
        2 * (Ct * ChaosF.logScale N ^ mt * likelihoodScale N) +
          2 * (Cs * ChaosF.logScale N ^ mt * likelihoodScale N) := by ring
    rw [hsplit2]
    linarith
  · intro i hi
    have hiD : i ∉ Dt := fun h => hi (Finset.mem_union_left _ h)
    have hiF : i ∉ Fast := fun h => hi (Finset.mem_union_right _ h)
    exact not_lt.1 fun h => hiF ((hFastMem i).2 h)
  · intro i hi
    have hiD : i ∉ Dt := fun h => hi (Finset.mem_union_left _ h)
    have hiF : i ∉ Fast := fun h => hi (Finset.mem_union_right _ h)
    have hspd : ‖(Z i).2‖ ≤ ChaosF.logScale N ^ 2 := not_lt.1 fun h => hiF ((hFastMem i).2 h)
    have hvN : ‖(Z i).2‖ ≤ (N : ℝ) ^ 3 := (norm_snd_le (Z i)).trans (hZ3' i)
    have hu0 : I.a - I.from' back ∈ Icc (-1 : ℝ) 1 :=
      ⟨by linarith [hs.2, hIT.length, hhT], by linarith [hs.1]⟩
    have hxN : ‖(Z i).1 + (I.a - I.from' back) • (Z i).2‖ ≤ 2 * (N : ℝ) ^ 3 := by
      have h1 : ‖(I.a - I.from' back) • (Z i).2‖ ≤ ‖(Z i).2‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨hu0.1, hu0.2⟩)
      have h2 : ‖(Z i).1‖ ≤ (N : ℝ) ^ 3 := (norm_fst_le (Z i)).trans (hZ3' i)
      calc ‖(Z i).1 + (I.a - I.from' back) • (Z i).2‖
          ≤ ‖(Z i).1‖ + ‖(I.a - I.from' back) • (Z i).2‖ := norm_add_le _ _
        _ ≤ (N : ℝ) ^ 3 + (N : ℝ) ^ 3 := add_le_add h2 (h1.trans hvN)
        _ = 2 * (N : ℝ) ^ 3 := by ring
    have hv2 : ‖(Z i).2‖ ≤ 2 * (N : ℝ) ^ 3 := by linarith [pow_nonneg hNpos.le 3]
    have hLpos2 : 0 < ChaosF.logScale N ^ 2 + ‖(Z i).2‖ := by
      have := pow_pos (by linarith : (0 : ℝ) < ChaosF.logScale N) 2
      linarith [norm_nonneg (Z i).2]
    have hl : I.b - I.a ∈ Icc (0 : ℝ)
        (10 * I.h * ChaosF.logScale N ^ 2 / (ChaosF.logScale N ^ 2 + ‖(Z i).2‖)) := by
      refine ⟨by linarith [hIT.order], ?_⟩
      rw [le_div_iff₀ hLpos2]
      have h1 : (I.b - I.a) * (ChaosF.logScale N ^ 2 + ‖(Z i).2‖) ≤
          I.h * (2 * ChaosF.logScale N ^ 2) :=
        mul_le_mul hIT.length (by linarith) (by linarith [norm_nonneg (Z i).2]) hh0.le
      have h2 : 0 ≤ I.h * ChaosF.logScale N ^ 2 := mul_nonneg hh0.le (sq_nonneg _)
      nlinarith
    have hcount := hDtP ((Z i).1 + (I.a - I.from' back) • (Z i).2) (Z i).2 hxN hv2
      (I.a - I.from' back) hu0 (I.b - I.a) hl
    have hD2 : (1 + (N : ℝ) * I.h * dPlus I.h N ^ 2) = 2 := by linarith [hD]
    rw [hD2] at hcount
    have hsub : ((((Dt ∪ Fast)ᶜ).erase i).filter fun j => I.near E back (Z i) (Z j)) ⊆
        (Dtᶜ.filter fun j => ‖(Z j).2‖ ≤ ChaosF.logScale N ^ 2 ∧
          ∃ u ∈ Icc (I.a - I.from' back) (I.a - I.from' back + (I.b - I.a)),
            ‖(((Z i).1 + (I.a - I.from' back) • (Z i).2) + (u - (I.a - I.from' back)) • (Z i).2) -
              ((Z j).1 + u • (Z j).2)‖ ≤ 20 * dPlus I.h N) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_compl, Finset.mem_union,
        not_or] at hj
      obtain ⟨⟨_, hjD, hjF⟩, hnear⟩ := hj
      have hjspd : ‖(Z j).2‖ ≤ ChaosF.logScale N ^ 2 :=
        not_lt.1 fun h => hjF ((hFastMem j).2 h)
      obtain ⟨u, hu, hdist⟩ := prc_near_witness I E back (Z i) (Z j) hnear hIT.order hdp
      have hdist' : ‖(E.φ u (I.from' back) (Z i)).1 - (E.φ u (I.from' back) (Z j)).1‖ <
          2 * dPlus I.h N := hdist
      have e1 := prc_flow_err hdat hflow hIT.start hIT.order hIT.stop hIT.length hh0.le hs
        (Z i) u hu
      have e2 := prc_flow_err hdat hflow hIT.start hIT.order hIT.stop hIT.length hh0.le hs
        (Z j) u hu
      have htri := prc_tri4 (E.φ u (I.from' back) (Z i)).1 (E.φ u (I.from' back) (Z j)).1
        ((Z i).1 + (u - I.from' back) • (Z i).2) ((Z j).1 + (u - I.from' back) • (Z j).2)
      have hC' : Cf * I.h * I.h ≤ 9 * dPlus I.h N := by
        have : Cf * I.h * I.h = Cf * I.h ^ 2 := by ring
        linarith
      have hkey : (Z i).1 + (I.a - I.from' back) • (Z i).2 +
          ((u - I.from' back) - (I.a - I.from' back)) • (Z i).2 =
            (Z i).1 + (u - I.from' back) • (Z i).2 := by
        rw [add_assoc, ← add_smul,
          show (I.a - I.from' back) + ((u - I.from' back) - (I.a - I.from' back)) =
            u - I.from' back by ring]
      refine Finset.mem_filter.2 ⟨Finset.mem_compl.2 hjD, hjspd,
        u - I.from' back, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
      rw [hkey]
      linarith
    have hcardR := (Nat.cast_le (α := ℝ)).2 (Finset.card_le_card hsub)
    have hfin2 : Ct * ChaosF.logScale N ^ mt * 2 ≤ 2 * (Ct + Cs) * ChaosF.logScale N ^ mt := by
      have := mul_nonneg (mul_nonneg hCs.le hLm0) zero_le_two
      nlinarith
    exact hcardR.trans (hcount.trans hfin2)

end ChaosF.Proofs

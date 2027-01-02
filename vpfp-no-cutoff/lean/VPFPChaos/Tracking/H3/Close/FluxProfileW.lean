module
public import VPFPChaos.Tracking.H3.Close.FluxMainW
public import VPFPChaos.Tracking.H3.Close.FluxProfileMeas
/-!
# H3 exterior exchangeability: exact weighted profile pairing
We prove the exact exchangeability pairing for the weight-ratio corrected
exterior profile `trkH3W_extProfile`: for every measurable bounded velocity
field `Y`, its integral against `trkH3W_extProfile` is the exterior flux pairing
against the `k`-th weighted marginal.
-/
@[expose] public section
namespace VPFPChaos.Tracking.H3Close
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X3
open VPFPChaos.Tracking.H3
open VPFPChaos.Tracking.Support
open VPFPChaos.Tracking.F3
set_option maxHeartbeats 800000 in
/-- Exact exchangeability pairing for the weight-ratio corrected exterior
profile. -/
theorem trkH3W_extProfile_pairing
    {T C0 m κ ν L0 C₀' t s : ℝ} {N n : ℕ}
    {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ) {b M0 : ℝ}
    {E : ℝ → Pos → Pos} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ) (hN : 2 ≤ N) (hL0 : 0 < L0)
    (hIn : InRange L0 ν N)
    (hnlow : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    (hD : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH3_IsSolN N ν T ω.1 ω.2 (Z ω))
    {k : ℕ} (hk : k ≤ n) (hk1 : k + 1 ≤ n) {α : ℝ}
    (hα : α = 0 ∨ α = (trkH3_a N) ^ 2 ∨ α = -((trkH3_a N) ^ 2))
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    (hB : trkH3_Backward ν t E u Gfun)
    (ht : t ∈ Icc (0 : ℝ) T) (hs : s ∈ Icc (0 : ℝ) t)
    (i : Fin k) {Y : (Fin k → Phase) → Pos} (hYm : Measurable Y)
    (hYb : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖Y z‖ ≤ C) :
    Integrable (fun z : Fin k → Phase =>
        inner ℝ (trkH3W_extProfile φ m N b M0 T E k hk1 α u Gfun mfun
          fIn W Z t s i z) (Y z)) (volume : Measure (Fin k → Phase)) ∧
    (∫ z : Fin k → Phase,
        inner ℝ (trkH3W_extProfile φ m N b M0 T E k hk1 α u Gfun mfun
          fIn W Z t s i z) (Y z) ∂(volume : Measure (Fin k → Phase))) =
      ∫ ω, inner ℝ (trkH3_m6_fluxExt φ N k Z s hk ω i)
          (Y (trkH3_m6_proj n k hk Z s ω))
        ∂(trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s) := by
  classical
  let P : Measure (Config n × Noise n) := sampleLaw n fIn W
  let μk : Measure (Config n × Noise n) := trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s
  let μ1 : Measure (Config n × Noise n) :=
    trkH3_m6_μw φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s
  let kIdx : Fin n := trkH3W_kIdx hk1
  let a : ℝ := trkH3_a N
  let hd1 : (Fin (k + 1) → Phase) → ℝ := trkH3_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s
  let C : ℝ := ((n : ℝ) - (k : ℝ)) / (N : ℝ)
  let F : Fin n → (Config n × Noise n) → ℝ := fun l ω =>
    inner ℝ (trkH3_A φ a ((Z ω s (Fin.castLE hk i)).1 - (Z ω s l).1))
      (Y (trkH3_m6_proj n k hk Z s ω))
  let G : (Fin (k + 1) → Phase) → ℝ := fun w =>
    inner ℝ (trkH3_A φ a ((w i.castSucc).1 - (w (Fin.last k)).1))
        (Y (fun j : Fin k => w j.castSucc)) *
      Real.exp (α * (u s (w (Fin.last k)) - mfun t))
  let V : (Fin k → Phase) × (Fin 1 → Phase) → Pos := fun p =>
    (hd1 (Fin.append p.1 p.2) *
        Real.exp (α * (u s ((Fin.append p.1 p.2) (Fin.last k)) - mfun t))) •
      trkH3_A φ a ((p.1 i).1 - (p.2 0).1)
  obtain ⟨CY, hCY0, hCY⟩ := hYb
  have hA_meas : Measurable (fun x : Pos => trkH3_A φ a x) :=
    trkH3Close_A_measurable hφ (trkH3_a_pos hN)
  have hG_meas : Measurable G := by
    simpa [G] using trkH3W_G_meas (φ := φ) (a := a) (k := k) (α := α) (u := u)
      (mfun := mfun) (t := t) (s := s) (Y := Y) (i := i) hA_meas
      ((hB.contDiff_z s hs).continuous).measurable hYm
  have hd1_meas : Measurable hd1 :=
    trkSupport_trkH3_hdens_measurable φ m N b M0 T E (k + 1) hk1 α u Gfun mfun
      fIn W Z t s
  have hd1_nn : ∀ w, 0 ≤ hd1 w :=
    trkSupport_trkH3_hdens_nonneg φ m N b M0 T E (k + 1) hk1 α u Gfun mfun
      fIn W Z t s
  have hV_meas : Measurable V := by
    simpa [V] using trkH3W_V_meas (φ := φ) (a := a) (k := k) (α := α) (u := u)
      (mfun := mfun) (t := t) (s := s) (hd1 := hd1) (i := i) hA_meas hd1_meas
      ((hB.contDiff_z s hs).continuous).measurable
  have hG_proj : ∀ ω : Config n × Noise n,
      G (trkH3_m6_proj n (k + 1) hk1 Z s ω) =
        Real.exp (α * (u s (Z ω s kIdx) - mfun t)) * F kIdx ω := by
    intro ω
    have hpref : (fun j : Fin k =>
        trkH3_m6_proj n (k + 1) hk1 Z s ω j.castSucc) =
        trkH3_m6_proj n k hk Z s ω := by
      funext j
      exact trkH3W_proj_castSucc hk hk1 Z s ω j
    have hfirst : trkH3_m6_proj n (k + 1) hk1 Z s ω i.castSucc =
        trkH3_m6_proj n k hk Z s ω i :=
      trkH3W_proj_castSucc hk hk1 Z s ω i
    have hlast : trkH3_m6_proj n (k + 1) hk1 Z s ω (Fin.last k) = Z ω s kIdx := by
      simpa [kIdx] using trkH3W_proj_last hk1 Z s ω
    simp only [G, F, hpref, hfirst, hlast]
    rw [show trkH3_m6_proj n k hk Z s ω i = Z ω s (Fin.castLE hk i) from rfl]
    ring_nf
  have hIntHd1 : Integrable hd1 (volume : Measure (Fin (k + 1) → Phase)) :=
    trkH3W_hdens_integrable (M0 := M0) (b := b) (φ := φ) hT hm hκ hφ hL0 hN hIn hD
      hnlow hZ ht hB mfun hs hk1 hα
  obtain ⟨⟨D, hD0, hDle⟩, hDzero⟩ :=
    trkH3W_hdens_bound_support (M0 := M0) (b := b) (φ := φ) hT hm hκ hφ hL0 hN hIn hD
      hnlow hZ ht hB mfun hs hk1 hα
  obtain ⟨Mu0, hMu0⟩ := hB.u_bounded
  let Mu : ℝ := max Mu0 0
  have hMu_nn : 0 ≤ Mu := le_max_right _ _
  have hu_bd : ∀ r ∈ Icc (0 : ℝ) t, ∀ z : Phase, |u r z| ≤ Mu := by
    intro r hr z
    exact (hMu0 r hr z).trans (le_max_left _ _)
  let R : ℝ := Real.exp (|α| * (Mu + |mfun t|))
  have hR_pos : 0 < R := Real.exp_pos _
  have hG_bound : ∀ w : Fin (k + 1) → Phase,
      w ∈ trkH3Fin_support N m (k + 1) → ‖G w‖ ≤ CY * (N : ℝ) ^ 8 * R := by
    intro w hw
    have hsep : (N : ℝ) ^ (-4 : ℝ) <
        ‖(w i.castSucc).1 - (w (Fin.last k)).1‖ := by
      refine hw.2 i.castSucc (Fin.last k) ?_
      intro h
      have hv : (i.castSucc : ℕ) = (Fin.last k : ℕ) := congrArg Fin.val h
      simp at hv
      omega
    have hA_bound : ‖trkH3_A φ a ((w i.castSucc).1 - (w (Fin.last k)).1)‖ ≤
        (N : ℝ) ^ 8 := trkH3W_A_norm_le_all hφ hN (Or.inr hsep.le)
    have hinner : ‖inner ℝ (trkH3_A φ a ((w i.castSucc).1 - (w (Fin.last k)).1))
        (Y (fun j : Fin k => w j.castSucc))‖ ≤ CY * (N : ℝ) ^ 8 := by
      calc _ ≤ ‖trkH3_A φ a ((w i.castSucc).1 - (w (Fin.last k)).1)‖ *
            ‖Y (fun j : Fin k => w j.castSucc)‖ := abs_real_inner_le_norm _ _
        _ ≤ (N : ℝ) ^ 8 * CY :=
            mul_le_mul hA_bound (hCY _) (norm_nonneg _) (pow_nonneg (Nat.cast_nonneg N) 8)
        _ = CY * (N : ℝ) ^ 8 := by ring
    have hhexp : |Real.exp (α * (u s (w (Fin.last k)) - mfun t))| ≤ R := by
      rw [abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      have hu : |u s (w (Fin.last k))| ≤ Mu := hu_bd s hs (w (Fin.last k))
      calc α * (u s (w (Fin.last k)) - mfun t)
          = α * (u s (w (Fin.last k)) - mfun t) := rfl
        _ ≤ |α * (u s (w (Fin.last k)) - mfun t)| := le_abs_self _
        _ = |α| * |u s (w (Fin.last k)) - mfun t| := abs_mul _ _
        _ ≤ |α| * (|u s (w (Fin.last k))| + |mfun t|) := by
            exact mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg α)
        _ ≤ |α| * (Mu + |mfun t|) := by
            exact mul_le_mul_of_nonneg_left (add_le_add hu le_rfl) (abs_nonneg α)
    have hnorm : ‖G w‖ =
        ‖inner ℝ (trkH3_A φ a ((w i.castSucc).1 - (w (Fin.last k)).1))
          (Y (fun j : Fin k => w j.castSucc))‖ *
          |Real.exp (α * (u s (w (Fin.last k)) - mfun t))| := by
      unfold G
      rw [norm_mul]
      simp [Real.norm_eq_abs]
    rw [hnorm]
    calc ‖inner ℝ (trkH3_A φ a ((w i.castSucc).1 - (w (Fin.last k)).1))
          (Y (fun j : Fin k => w j.castSucc))‖ *
          |Real.exp (α * (u s (w (Fin.last k)) - mfun t))|
        ≤ (CY * (N : ℝ) ^ 8) * R :=
          mul_le_mul hinner hhexp (abs_nonneg _) (mul_nonneg hCY0
            (pow_nonneg (Nat.cast_nonneg N) 8))
      _ = CY * (N : ℝ) ^ 8 * R := by ring
  have hf_bound : ∀ᵐ w ∂(volume : Measure (Fin (k + 1) → Phase)),
      ‖hd1 w * G w‖ ≤ (CY * (N : ℝ) ^ 8 * R) * hd1 w := by
    filter_upwards [hDzero] with w hw
    by_cases hmem : w ∈ trkH3Fin_support N m (k + 1)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hd1_nn w)]
      have hb := hG_bound w hmem
      rw [Real.norm_eq_abs] at hb
      calc hd1 w * |G w| ≤ hd1 w * (CY * (N : ℝ) ^ 8 * R) :=
            mul_le_mul_of_nonneg_left hb (hd1_nn w)
        _ = (CY * (N : ℝ) ^ 8 * R) * hd1 w := by ring
    · have hzero : hd1 w = 0 := hw hmem
      simp [hzero]
  have hIntF : Integrable (fun w : Fin (k + 1) → Phase => hd1 w * G w)
      (volume : Measure (Fin (k + 1) → Phase)) := by
    have hmeasFG : Measurable (fun w : Fin (k + 1) → Phase => hd1 w * G w) :=
      hd1_meas.mul hG_meas
    refine Integrable.mono' (hIntHd1.const_mul (CY * (N : ℝ) ^ 8 * R))
      hmeasFG.aestronglyMeasurable ?_
    refine hf_bound.mono fun w hw => ?_
    simpa [Real.norm_of_nonneg (mul_nonneg hCY0 (mul_nonneg
      (pow_nonneg (Nat.cast_nonneg N) 8) hR_pos.le))] using hw
  have hwtk_ae := trkH3W_weight_ofReal_aemeasurable (φ := φ) (t := t) (s := s)
    (b := b) (M0 := M0) (α := α) (u := u) (Gfun := Gfun) (mfun := mfun)
    hφ hT hm hκ hN hL0 hIn hnlow hD hZ hk hB ht hs
  have hwt1_ae := trkH3W_weight_ofReal_aemeasurable (φ := φ) (t := t) (s := s)
    (b := b) (M0 := M0) (α := α) (u := u) (Gfun := Gfun) (mfun := mfun)
    hφ hT hm hκ hN hL0 hIn hnlow hD hZ hk1 hB ht hs
  have hconv1 : (∫ ω, F kIdx ω ∂μk) =
      ∫ ω, trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω * F kIdx ω ∂P := by
    calc (∫ ω, F kIdx ω ∂μk)
        = ∫ ω, (ENNReal.ofReal
            (trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω)).toReal •
              F kIdx ω ∂P :=
          integral_withDensity_eq_integral_toReal_smul₀ hwtk_ae
            (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (F kIdx)
      _ = ∫ ω, trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω *
              F kIdx ω ∂P := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
          dsimp only
          rw [ENNReal.toReal_ofReal (trkH3_m6_weight_nonneg φ m N b M0 T E k hk α u Gfun
            mfun Z t s ω), smul_eq_mul]
  have hconv1' : (∫ ω, trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω *
        F kIdx ω ∂P) =
      ∫ ω, trkH3_weight φ m N b M0 T E (k + 1) hk1 α u Gfun mfun Z t s ω *
              (Real.exp (α * (u s (Z ω s kIdx) - mfun t)) * F kIdx ω) ∂P := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [trkH3W_weight_succ_eq (φ := φ) (m := m) (N := N) (b := b) (M0 := M0)
      (T := T) (E := E) hk hk1 α u Gfun mfun Z t s ω]
    ring
  have hconv2 : (∫ ω, trkH3_weight φ m N b M0 T E (k + 1) hk1 α u Gfun mfun Z t s ω *
        (Real.exp (α * (u s (Z ω s kIdx) - mfun t)) * F kIdx ω) ∂P) =
      ∫ ω, (Real.exp (α * (u s (Z ω s kIdx) - mfun t)) * F kIdx ω) ∂μ1 := by
    have h := integral_withDensity_eq_integral_toReal_smul₀ hwt1_ae
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
      (fun ω => Real.exp (α * (u s (Z ω s kIdx) - mfun t)) * F kIdx ω)
    calc (∫ ω, trkH3_weight φ m N b M0 T E (k + 1) hk1 α u Gfun mfun Z t s ω *
            (Real.exp (α * (u s (Z ω s kIdx) - mfun t)) * F kIdx ω) ∂P)
        = ∫ ω, (ENNReal.ofReal
            (trkH3_weight φ m N b M0 T E (k + 1) hk1 α u Gfun mfun Z t s ω)).toReal •
              (Real.exp (α * (u s (Z ω s kIdx) - mfun t)) * F kIdx ω) ∂P := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
          dsimp only
          rw [ENNReal.toReal_ofReal (trkH3_m6_weight_nonneg φ m N b M0 T E (k + 1) hk1
            α u Gfun mfun Z t s ω), smul_eq_mul]
      _ = ∫ ω, (Real.exp (α * (u s (Z ω s kIdx) - mfun t)) * F kIdx ω) ∂μ1 := h.symm
  have hconv3 : (∫ ω, (Real.exp (α * (u s (Z ω s kIdx) - mfun t)) * F kIdx ω) ∂μ1) =
      ∫ ω, G (trkH3_m6_proj n (k + 1) hk1 Z s ω) ∂μ1 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only
    exact (hG_proj ω).symm
  have hconv4 : (∫ ω, G (trkH3_m6_proj n (k + 1) hk1 Z s ω) ∂μ1) =
      ∫ w : Fin (k + 1) → Phase, hd1 w * G w ∂(volume : Measure (Fin (k + 1) → Phase)) :=
    trkH3W_integral_hk_succ (φ := φ) (t := t) (s := s) hφ hT hm hκ hN hL0 hIn hnlow hD
      hZ hk hk1 hB ht hs hα hG_meas
  have hIntF_eq : (∫ ω, F kIdx ω ∂μk) =
      ∫ w : Fin (k + 1) → Phase, hd1 w * G w
        ∂(volume : Measure (Fin (k + 1) → Phase)) :=
    hconv1.trans (hconv1'.trans (hconv2.trans (hconv3.trans hconv4)))
  have hVinner : ∀ p : (Fin k → Phase) × (Fin 1 → Phase),
      inner ℝ (V p) (Y p.1) = hd1 (Fin.append p.1 p.2) * G (Fin.append p.1 p.2) := by
    intro p
    unfold V G
    rw [real_inner_smul_left]
    have hlast : (Fin.append p.1 p.2) (Fin.last k) = p.2 0 := trkH3W_append_last p.1 p.2
    have hpref : (fun j : Fin k => (Fin.append p.1 p.2) j.castSucc) = p.1 := by
      funext j
      have hc : j.castSucc = Fin.castAdd 1 j := by ext; simp
      rw [hc, Fin.append_left]
    have hci : (Fin.append p.1 p.2) i.castSucc = p.1 i := by
      have hc : i.castSucc = Fin.castAdd 1 i := by ext; simp
      rw [hc, Fin.append_left]
    rw [hlast, hpref, hci]
    ring
  have hDzeroApp : ∀ᵐ p ∂((volume : Measure (Fin k → Phase)).prod
      (volume : Measure (Fin 1 → Phase))),
      Fin.append p.1 p.2 ∉ trkH3Fin_support N m (k + 1) →
        hd1 (Fin.append p.1 p.2) = 0 := by
    have hmp := trkH3_measurePreserving_append k 1
    exact hmp.quasiMeasurePreserving.ae hDzero
  have hV_bound : ∀ᵐ p ∂((volume : Measure (Fin k → Phase)).prod
      (volume : Measure (Fin 1 → Phase))),
      ‖V p‖ ≤ ((N : ℝ) ^ 8 * R) * hd1 (Fin.append p.1 p.2) := by
    filter_upwards [hDzeroApp] with p hp
    by_cases hmem : Fin.append p.1 p.2 ∈ trkH3Fin_support N m (k + 1)
    · have hsep : (N : ℝ) ^ (-4 : ℝ) <
          ‖((Fin.append p.1 p.2) i.castSucc).1 -
            ((Fin.append p.1 p.2) (Fin.last k)).1‖ := by
        refine hmem.2 i.castSucc (Fin.last k) ?_
        intro h
        have hv : (i.castSucc : ℕ) = (Fin.last k : ℕ) := congrArg Fin.val h
        simp at hv
        omega
      have hAi : ‖trkH3_A φ a ((p.1 i).1 - (p.2 0).1)‖ ≤ (N : ℝ) ^ 8 := by
        have hlast : (Fin.append p.1 p.2) (Fin.last k) = p.2 0 := trkH3W_append_last p.1 p.2
        have hprefi : (Fin.append p.1 p.2) i.castSucc = p.1 i := by
          have hc : i.castSucc = Fin.castAdd 1 i := by ext; simp
          rw [hc, Fin.append_left]
        rw [hlast, hprefi] at hsep
        exact trkH3W_A_norm_le_all hφ hN (Or.inr hsep.le)
      have hhd_nn := hd1_nn (Fin.append p.1 p.2)
      have hexp : Real.exp (α * (u s ((Fin.append p.1 p.2) (Fin.last k)) - mfun t)) ≤ R := by
        refine Real.exp_le_exp.mpr ?_
        have hu : |u s ((Fin.append p.1 p.2) (Fin.last k))| ≤ Mu :=
          hu_bd s hs ((Fin.append p.1 p.2) (Fin.last k))
        calc α * (u s ((Fin.append p.1 p.2) (Fin.last k)) - mfun t)
            ≤ |α * (u s ((Fin.append p.1 p.2) (Fin.last k)) - mfun t)| := le_abs_self _
          _ = |α| * |u s ((Fin.append p.1 p.2) (Fin.last k)) - mfun t| := abs_mul _ _
          _ ≤ |α| * (|u s ((Fin.append p.1 p.2) (Fin.last k))| + |mfun t|) :=
              mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg α)
          _ ≤ |α| * (Mu + |mfun t|) :=
              mul_le_mul_of_nonneg_left (add_le_add hu le_rfl) (abs_nonneg α)
      unfold V
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hhd_nn (Real.exp_pos _).le)]
      have hcoef : hd1 (Fin.append p.1 p.2) *
          Real.exp (α * (u s ((Fin.append p.1 p.2) (Fin.last k)) - mfun t)) ≤
          hd1 (Fin.append p.1 p.2) * R :=
        mul_le_mul_of_nonneg_left hexp hhd_nn
      calc hd1 (Fin.append p.1 p.2) *
            Real.exp (α * (u s ((Fin.append p.1 p.2) (Fin.last k)) - mfun t)) *
            ‖trkH3_A φ a ((p.1 i).1 - (p.2 0).1)‖
          ≤ (hd1 (Fin.append p.1 p.2) * R) * (N : ℝ) ^ 8 :=
            mul_le_mul hcoef hAi (norm_nonneg _) (mul_nonneg hhd_nn hR_pos.le)
        _ = ((N : ℝ) ^ 8 * R) * hd1 (Fin.append p.1 p.2) := by ring
    · have hzero : hd1 (Fin.append p.1 p.2) = 0 := hp hmem
      simp [V, hzero]
  have hIntHdApp : Integrable (fun p : (Fin k → Phase) × (Fin 1 → Phase) =>
      hd1 (Fin.append p.1 p.2))
      ((volume : Measure (Fin k → Phase)).prod (volume : Measure (Fin 1 → Phase))) := by
    have hmp := trkH3_measurePreserving_append k 1
    exact (hmp.integrable_comp hIntHd1.aestronglyMeasurable).mpr hIntHd1
  have hV_int : Integrable V ((volume : Measure (Fin k → Phase)).prod
      (volume : Measure (Fin 1 → Phase))) := by
    refine Integrable.mono' (hIntHdApp.const_mul ((N : ℝ) ^ 8 * R))
      hV_meas.aestronglyMeasurable ?_
    filter_upwards [hV_bound] with p hp
    simpa [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg N) 8) hR_pos.le)]
      using hp
  have hmp := trkH3_measurePreserving_append k 1
  let e : (Fin k → Phase) × (Fin 1 → Phase) ≃ᵐ (Fin (k + 1) → Phase) :=
    (Fin.appendHomeomorph (X := Phase) k 1).toMeasurableEquiv
  have he : (fun p : (Fin k → Phase) × (Fin 1 → Phase) => Fin.append p.1 p.2) = ⇑e := rfl
  have hmp_e : MeasurePreserving e
      ((volume : Measure (Fin k → Phase)).prod (volume : Measure (Fin 1 → Phase)))
      (volume : Measure (Fin (k + 1) → Phase)) := by
    have h := hmp
    rwa [he] at h
  have hfg_meas : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) =>
      hd1 (Fin.append p.1 p.2) * G (Fin.append p.1 p.2)) :=
    (hd1_meas.mul hG_meas).comp (trkH3_append_measurable k 1)
  have hIntFProd : Integrable (fun p : (Fin k → Phase) × (Fin 1 → Phase) =>
      hd1 (Fin.append p.1 p.2) * G (Fin.append p.1 p.2))
      ((volume : Measure (Fin k → Phase)).prod (volume : Measure (Fin 1 → Phase))) :=
    (hmp.integrable_comp hIntF.aestronglyMeasurable).mpr hIntF
  have hF_vol_eq : (∫ w : Fin (k + 1) → Phase, hd1 w * G w
        ∂(volume : Measure (Fin (k + 1) → Phase))) =
      ∫ p : (Fin k → Phase) × (Fin 1 → Phase),
        hd1 (Fin.append p.1 p.2) * G (Fin.append p.1 p.2)
        ∂((volume : Measure (Fin k → Phase)).prod (volume : Measure (Fin 1 → Phase))) := by
    have hcomp := hmp_e.integral_comp' (fun w : Fin (k + 1) → Phase => hd1 w * G w)
    exact hcomp.symm
  have hF_prod_eq : (∫ p : (Fin k → Phase) × (Fin 1 → Phase),
        hd1 (Fin.append p.1 p.2) * G (Fin.append p.1 p.2)
        ∂((volume : Measure (Fin k → Phase)).prod (volume : Measure (Fin 1 → Phase)))) =
      ∫ z : Fin k → Phase, ∫ y : Fin 1 → Phase,
        hd1 (Fin.append z y) * G (Fin.append z y)
        ∂(volume : Measure (Fin 1 → Phase)) ∂(volume : Measure (Fin k → Phase)) :=
    integral_prod _ hIntFProd
  have hV_slice_ae : ∀ᵐ z : Fin k → Phase ∂(volume : Measure (Fin k → Phase)),
      Integrable (fun y : Fin 1 → Phase => V (z, y))
        (volume : Measure (Fin 1 → Phase)) := hV_int.prod_right_ae
  have hF_prod_slice_ae : ∀ᵐ z : Fin k → Phase ∂(volume : Measure (Fin k → Phase)),
      Integrable (fun y : Fin 1 → Phase =>
        hd1 (Fin.append z y) * G (Fin.append z y))
        (volume : Measure (Fin 1 → Phase)) := hIntFProd.prod_right_ae
  have hslice_eq : ∀ᵐ z : Fin k → Phase ∂(volume : Measure (Fin k → Phase)),
      (∫ y : Fin 1 → Phase, hd1 (Fin.append z y) * G (Fin.append z y)
        ∂(volume : Measure (Fin 1 → Phase))) =
        inner ℝ (∫ y : Fin 1 → Phase, V (z, y)
          ∂(volume : Measure (Fin 1 → Phase))) (Y z) := by
    filter_upwards [hV_slice_ae] with z hz
    have h1 : (∫ y : Fin 1 → Phase, hd1 (Fin.append z y) * G (Fin.append z y)
        ∂(volume : Measure (Fin 1 → Phase))) =
        ∫ y : Fin 1 → Phase, inner ℝ (V (z, y)) (Y z)
          ∂(volume : Measure (Fin 1 → Phase)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      exact (hVinner (z, y)).symm
    have h2 : (∫ y : Fin 1 → Phase, inner ℝ (V (z, y)) (Y z)
        ∂(volume : Measure (Fin 1 → Phase))) =
        inner ℝ (∫ y : Fin 1 → Phase, V (z, y)
          ∂(volume : Measure (Fin 1 → Phase))) (Y z) := by
      have hcomm := (innerSL ℝ (Y z)).integral_comp_comm hz
      simpa [innerSL_apply_apply, real_inner_comm] using hcomm
    exact h1.trans h2
  have hInt_slices : (∫ w : Fin (k + 1) → Phase, hd1 w * G w
        ∂(volume : Measure (Fin (k + 1) → Phase))) =
      ∫ z : Fin k → Phase, inner ℝ (∫ y : Fin 1 → Phase, V (z, y)
        ∂(volume : Measure (Fin 1 → Phase))) (Y z)
        ∂(volume : Measure (Fin k → Phase)) := by
    rw [hF_vol_eq, hF_prod_eq]
    exact integral_congr_ae hslice_eq
  have hprof_eq : ∀ z : Fin k → Phase,
      trkH3W_extProfile φ m N b M0 T E k hk1 α u Gfun mfun fIn W Z t s i z =
        C • ∫ y : Fin 1 → Phase, V (z, y)
          ∂(volume : Measure (Fin 1 → Phase)) := by
    intro z
    unfold trkH3W_extProfile V C
    rfl
  have hLHS_eq : (∫ z : Fin k → Phase,
        inner ℝ (trkH3W_extProfile φ m N b M0 T E k hk1 α u Gfun mfun
          fIn W Z t s i z) (Y z) ∂(volume : Measure (Fin k → Phase))) =
      C * ∫ z : Fin k → Phase, inner ℝ (∫ y : Fin 1 → Phase, V (z, y)
        ∂(volume : Measure (Fin 1 → Phase))) (Y z)
        ∂(volume : Measure (Fin k → Phase)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [hprof_eq z, real_inner_smul_left]
  have hIntLHS : Integrable (fun z : Fin k → Phase =>
      inner ℝ (trkH3W_extProfile φ m N b M0 T E k hk1 α u Gfun mfun
        fIn W Z t s i z) (Y z)) (volume : Measure (Fin k → Phase)) := by
    have hProj : Integrable (fun z : Fin k → Phase =>
        ∫ y : Fin 1 → Phase, hd1 (Fin.append z y) * G (Fin.append z y)
          ∂(volume : Measure (Fin 1 → Phase))) (volume : Measure (Fin k → Phase)) :=
      hIntFProd.integral_prod_left
    have hR : Integrable (fun z : Fin k → Phase =>
        inner ℝ (∫ y : Fin 1 → Phase, V (z, y)
          ∂(volume : Measure (Fin 1 → Phase))) (Y z))
        (volume : Measure (Fin k → Phase)) :=
      hProj.congr hslice_eq
    have hL : (fun z : Fin k → Phase =>
        inner ℝ (trkH3W_extProfile φ m N b M0 T E k hk1 α u Gfun mfun
          fIn W Z t s i z) (Y z)) =
        fun z : Fin k → Phase =>
          C * inner ℝ (∫ y : Fin 1 → Phase, V (z, y)
            ∂(volume : Measure (Fin 1 → Phase))) (Y z) := by
      funext z
      rw [hprof_eq z, real_inner_smul_left]
    rw [hL]
    exact hR.const_mul C
  refine ⟨hIntLHS, ?_⟩
  have htail := trkH3W_fluxExt_integral_eq_tail (φ := φ) (t := t) (s := s)
    (b := b) (M0 := M0)
    hφ hT hm hκ hN hL0 hIn hnlow hD hZ hk hk1 (α := α) (u := u) (Gfun := Gfun)
    (mfun := mfun) hB ht hs i hYm ⟨CY, hCY0, hCY⟩
  rw [hLHS_eq, htail, hIntF_eq, hInt_slices]
end VPFPChaos.Tracking.H3Close

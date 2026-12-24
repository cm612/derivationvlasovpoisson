module

public import RieszChaos.Proofs.TbModel
public import RieszChaos.Proofs.TbVel
public import RieszChaos.Proofs.RegKernelFlow

/-!
# Encounter estimate along the Vlasov flow (brief File 2 `TbEnc`, `tb_encounter`, `tb_encounter_stable`)

Deterministic flow estimates for a `PathLossProfile` with a Vlasov frame `Φ`:
* `tb_vel_lip`, `tb_pos_lip`: the velocity and position of `Φ_{u,0} z` along `u ∈ [0,t]`;
* `tb_Y_bound`: `Y(s) = X_s - X'_s` stays within `δ r + (2δ + 2 C_E t)|s-σ|` of `r e + (s-σ) w`;
* `tb_bKernel_eq`: `bKernel (pulledBackKernel 2 f Φ) s z z'` equals
  `⟪ψ - ψ', K(Y)⟫ - ⟪ψ,E⟫ - ⟪ψ',E'⟫`, using that `K` is odd;
* `tb_E_integrable`: the field terms are interval integrable (measurable via `derivWithin`).

The encounter theorem is built from `tb_model` applied to `τ = s - σ`.
-/

@[expose] public section

open MeasureTheory Filter Topology Metric Set
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos

/-- The second component of a curve has the second component of its derivative. -/
lemma tb_snd_hasDerivWithinAt {g : ℝ → Phase} {g' : Phase} {s : Set ℝ} {x : ℝ}
    (h : HasDerivWithinAt g g' s x) : HasDerivWithinAt (fun u => (g u).2) g'.2 s x := by
  have h2 := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt x h
  exact h2

/-- The first component of a curve has the first component of its derivative. -/
lemma tb_fst_hasDerivWithinAt {g : ℝ → Phase} {g' : Phase} {s : Set ℝ} {x : ℝ}
    (h : HasDerivWithinAt g g' s x) : HasDerivWithinAt (fun u => (g u).1) g'.1 s x := by
  have h2 := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt x h
  exact h2

/-- Mean value bound for `Pos`-valued functions on `[a,b]`. -/
lemma tb_mv {F F' : ℝ → Pos} {a b C : ℝ}
    (hF : ∀ u ∈ Icc a b, HasDerivWithinAt F (F' u) (Icc a b) u)
    (hC : ∀ u ∈ Icc a b, ‖F' u‖ ≤ C) {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ‖F y - F x‖ ≤ C * ‖y - x‖ :=
  Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hF hC (convex_Icc a b) hx hy

/-- Time zero lies in `[0, T+1]`. -/
lemma tb_zero_mem {T : ℝ} (hT : 0 < T) : (0 : ℝ) ∈ profileTimeInterval T :=
  ⟨le_rfl, by linarith⟩

/-- Uniform bound on the Riesz field, from the bounded Lipschitz field hypothesis. -/
lemma tb_field_bound {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f) :
    ∃ CE : ℝ, 0 ≤ CE ∧ ∀ u ∈ profileTimeInterval T, ∀ x : Pos, ‖rieszField 2 f u x‖ ≤ CE := by
  obtain ⟨C, hC0, hC⟩ := h.field_boundedLipschitz.bounded
  exact ⟨C, hC0, fun u hu x => hC u hu (x, 0)⟩

/-- Uniform bound on the velocity score, from the bounded Lipschitz score hypothesis. -/
lemma tb_score_bound {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f) :
    ∃ Cψ : ℝ, 0 ≤ Cψ ∧ ∀ u ∈ profileTimeInterval T, ∀ q : Phase,
      ‖velocityScore f u q‖ ≤ Cψ := by
  obtain ⟨C, hC0, hC⟩ := h.score_boundedLipschitz.bounded
  exact ⟨C, hC0, fun u hu q => hC u hu q⟩

/-- Derivative of the frame flow along `[0,t] ⊆ [0,T+1]`. -/
lemma tb_flow_deriv {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovFrame 2 T f Φ) (h : PathLossProfile T f) {t : ℝ} (ht : t ≤ T) (z : Phase) :
    ∀ u ∈ Icc 0 t, HasDerivWithinAt (fun r => Φ r 0 z)
      (vlasovField 2 f u (Φ u 0 z)) (Icc 0 t) u := by
  intro u hu
  have hsub : Icc 0 t ⊆ profileTimeInterval T := Icc_subset_Icc_right (by linarith)
  have huI : u ∈ profileTimeInterval T := hsub hu
  exact (hΦ.characteristics.deriv u huI 0 (tb_zero_mem h.hT) z).mono hsub

/-- Velocity of the frame flow is `C_E`-Lipschitz in time on `[0,t]`. -/
lemma tb_vel_lip {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovFrame 2 T f Φ) (h : PathLossProfile T f) {t : ℝ} (ht : t ≤ T)
    {CE : ℝ} (hCE : ∀ u ∈ profileTimeInterval T, ∀ x : Pos, ‖rieszField 2 f u x‖ ≤ CE)
    (z : Phase) {u σ : ℝ} (hu : u ∈ Icc 0 t) (hσ : σ ∈ Icc 0 t) :
    ‖(Φ u 0 z).2 - (Φ σ 0 z).2‖ ≤ CE * ‖u - σ‖ := by
  have hd : ∀ r ∈ Icc 0 t, HasDerivWithinAt (fun r => (Φ r 0 z).2)
      (rieszField 2 f r (position (Φ r 0 z))) (Icc 0 t) r := by
    intro r hr
    exact tb_snd_hasDerivWithinAt (tb_flow_deriv hΦ h ht z r hr)
  refine tb_mv hd (fun r hr => ?_) hσ hu
  have hsub : Icc 0 t ⊆ profileTimeInterval T := Icc_subset_Icc_right (by linarith)
  exact hCE r (hsub hr) _

/-- Position of the frame flow is Lipschitz in time with the velocity bound. -/
lemma tb_pos_lip {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovFrame 2 T f Φ) (h : PathLossProfile T f) {t : ℝ} (ht : t ≤ T)
    (z : Phase) {B : ℝ} (hB : ∀ r ∈ Icc 0 t, ‖(Φ r 0 z).2‖ ≤ B) {u σ : ℝ}
    (hu : u ∈ Icc 0 t) (hσ : σ ∈ Icc 0 t) :
    ‖(Φ u 0 z).1 - (Φ σ 0 z).1‖ ≤ B * ‖u - σ‖ := by
  have hd : ∀ r ∈ Icc 0 t, HasDerivWithinAt (fun r => (Φ r 0 z).1)
      ((Φ r 0 z).2) (Icc 0 t) r := by
    intro r hr
    exact tb_fst_hasDerivWithinAt (tb_flow_deriv hΦ h ht z r hr)
  exact tb_mv hd (fun r hr => hB r hr) hσ hu

/-- Trajectory bound: for `s, σ ∈ [0,t]` with `t ≤ 1` and `‖(Φ_{σ,0} z).2‖ ≤ R`,
the phase displacement `Φ_{s,0} z - Φ_{σ,0} z` has norm at most `(R + C_E) t`. -/
lemma tb_traj_dist {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovFrame 2 T f Φ) (h : PathLossProfile T f) {t : ℝ} (ht : t ≤ T) (ht1 : t ≤ 1)
    {CE : ℝ} (hCE0 : 0 ≤ CE)
    (hCE : ∀ u ∈ profileTimeInterval T, ∀ x : Pos, ‖rieszField 2 f u x‖ ≤ CE)
    (z : Phase) {σ R : ℝ} (hR0 : 0 ≤ R) (hR : ‖(Φ σ 0 z).2‖ ≤ R) {s : ℝ}
    (hs : s ∈ Icc 0 t) (hσ : σ ∈ Icc 0 t) :
    ‖Φ s 0 z - Φ σ 0 z‖ ≤ (R + CE) * t := by
  have ht0 : 0 ≤ t := le_trans hσ.1 hσ.2
  have hdist : ∀ r ∈ Icc 0 t, ‖r - σ‖ ≤ t := by
    intro r hr
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hr.1, hr.2, hσ.1, hσ.2]
  have hB : ∀ r ∈ Icc 0 t, ‖(Φ r 0 z).2‖ ≤ R + CE * t := by
    intro r hr
    have h1 := tb_vel_lip hΦ h ht hCE z hr hσ
    have h2 : CE * ‖r - σ‖ ≤ CE * t := mul_le_mul_of_nonneg_left (hdist r hr) hCE0
    have h3 : ‖(Φ r 0 z).2‖ ≤ ‖(Φ r 0 z).2 - (Φ σ 0 z).2‖ + ‖(Φ σ 0 z).2‖ := by
      have := norm_add_le ((Φ r 0 z).2 - (Φ σ 0 z).2) ((Φ σ 0 z).2)
      simpa using this
    linarith
  have hpos := tb_pos_lip hΦ h ht z hB hs hσ
  have hvel := tb_vel_lip hΦ h ht hCE z hs hσ
  have hst := hdist s hs
  have ha0 : 0 ≤ ‖s - σ‖ := norm_nonneg _
  have hBt : 0 ≤ R + CE * t := by positivity
  rw [Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub]
  apply max_le
  · have e1 : (R + CE * t) * ‖s - σ‖ ≤ (R + CE * t) * t :=
      mul_le_mul_of_nonneg_left hst hBt
    have e2 : (R + CE * t) * t ≤ (R + CE) * t := by
      nlinarith [mul_nonneg hCE0 ht0, mul_nonneg (mul_nonneg hCE0 ht0) (sub_nonneg.mpr ht1)]
    linarith
  · have e1 : CE * ‖s - σ‖ ≤ CE * t := mul_le_mul_of_nonneg_left hst hCE0
    have e2 : CE * t ≤ (R + CE) * t := by nlinarith
    linarith

/-- Distances between two points of `[0,t]`. -/
lemma tb_abs_sub_le {t u σ : ℝ} (hu : u ∈ Icc 0 t) (hσ : σ ∈ Icc 0 t) : ‖u - σ‖ ≤ t := by
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hu.1, hu.2, hσ.1, hσ.2]

/-- The model separation: `Y(s) = X_s - X'_s` stays close to `r e + (s-σ) w`. -/
lemma tb_Y_bound {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovFrame 2 T f Φ) (h : PathLossProfile T f) {t : ℝ} (ht : t ≤ T)
    {CE : ℝ} (hCE0 : 0 ≤ CE)
    (hCE : ∀ u ∈ profileTimeInterval T, ∀ x : Pos, ‖rieszField 2 f u x‖ ≤ CE)
    (z z' : Phase) {σ δ r : ℝ} (v v' e : Pos)
    (hv : ‖(Φ σ 0 z).2 - v‖ ≤ δ) (hv' : ‖(Φ σ 0 z').2 - v'‖ ≤ δ)
    (hY : ‖(Φ σ 0 z).1 - (Φ σ 0 z').1 - r • e‖ ≤ δ * r)
    {s : ℝ} (hs : s ∈ Icc 0 t) (hσ : σ ∈ Icc 0 t) :
    ‖(Φ s 0 z).1 - (Φ s 0 z').1 - (r • e + (s - σ) • (v - v'))‖ ≤
      δ * r + (2 * δ + 2 * CE * t) * ‖s - σ‖ := by
  set G : ℝ → Pos := fun u => (Φ u 0 z).1 - (Φ u 0 z').1 - (u - σ) • (v - v') with hGdef
  have hG : ∀ u ∈ Icc 0 t, HasDerivWithinAt G ((Φ u 0 z).2 - (Φ u 0 z').2 - (v - v')) (Icc 0 t) u := by
    intro u hu
    have h1 : HasDerivWithinAt (fun r => (Φ r 0 z).1) ((Φ u 0 z).2) (Icc 0 t) u :=
      tb_fst_hasDerivWithinAt (tb_flow_deriv hΦ h ht z u hu)
    have h1' : HasDerivWithinAt (fun r => (Φ r 0 z').1) ((Φ u 0 z').2) (Icc 0 t) u :=
      tb_fst_hasDerivWithinAt (tb_flow_deriv hΦ h ht z' u hu)
    have h2 : HasDerivWithinAt (fun r : ℝ => (r - σ) • (v - v')) (v - v') (Icc 0 t) u := by
      have := ((hasDerivWithinAt_id u (Icc 0 t)).sub_const σ).smul_const (v - v')
      simpa using this
    exact (h1.sub h1').sub h2
  have hbd : ∀ u ∈ Icc 0 t, ‖(Φ u 0 z).2 - (Φ u 0 z').2 - (v - v')‖ ≤ 2 * δ + 2 * CE * t := by
    intro u hu
    have e : (Φ u 0 z).2 - (Φ u 0 z').2 - (v - v') =
        ((Φ u 0 z).2 - (Φ σ 0 z).2) + ((Φ σ 0 z).2 - v) - ((Φ u 0 z').2 - (Φ σ 0 z').2)
          - ((Φ σ 0 z').2 - v') := by abel
    have a1 := tb_vel_lip hΦ h ht hCE z hu hσ
    have a2 := tb_vel_lip hΦ h ht hCE z' hu hσ
    have a3 : CE * ‖u - σ‖ ≤ CE * t := mul_le_mul_of_nonneg_left (tb_abs_sub_le hu hσ) hCE0
    rw [e]
    have n1 := norm_add_le ((Φ u 0 z).2 - (Φ σ 0 z).2) ((Φ σ 0 z).2 - v)
    have n2 := norm_sub_le (((Φ u 0 z).2 - (Φ σ 0 z).2) + ((Φ σ 0 z).2 - v))
      ((Φ u 0 z').2 - (Φ σ 0 z').2)
    have n3 := norm_sub_le ((((Φ u 0 z).2 - (Φ σ 0 z).2) + ((Φ σ 0 z).2 - v))
      - ((Φ u 0 z').2 - (Φ σ 0 z').2)) ((Φ σ 0 z').2 - v')
    have a4 : ‖(Φ u 0 z').2 - (Φ σ 0 z').2‖ ≤ CE * t := le_trans (a2) a3
    linarith
  have key := tb_mv hG (fun u hu => hbd u hu) hσ hs
  have e2 : (Φ s 0 z).1 - (Φ s 0 z').1 - (r • e + (s - σ) • (v - v')) =
      (G s - G σ) + ((Φ σ 0 z).1 - (Φ σ 0 z').1 - r • e) := by
    simp only [hGdef, sub_self, zero_smul, sub_zero]
    abel
  rw [e2]
  have n := norm_add_le (G s - G σ) ((Φ σ 0 z).1 - (Φ σ 0 z').1 - r • e)
  nlinarith [key, hY, n]

/-- `K` is odd. -/
lemma tb_K_neg (y : Pos) : rieszKernel 2 (-y) = -rieszKernel 2 y := by
  rw [tb_K_eq, tb_K_eq, norm_neg, smul_neg]

/-- Kernel identity: the symmetrised pulled-back kernel is the difference of the
score-weighted Coulomb term and the two field terms. -/
lemma tb_bKernel_eq {f : ℝ → Phase → ℝ} (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ)
    (z z' : Phase) :
    bKernel (pulledBackKernel 2 f Φ) s z z' =
      ⟪velocityScore f s (Φ s 0 z) - velocityScore f s (Φ s 0 z'),
        rieszKernel 2 ((Φ s 0 z).1 - (Φ s 0 z').1)⟫_ℝ
      - ⟪velocityScore f s (Φ s 0 z), rieszField 2 f s ((Φ s 0 z).1)⟫_ℝ
      - ⟪velocityScore f s (Φ s 0 z'), rieszField 2 f s ((Φ s 0 z').1)⟫_ℝ := by
  have hneg : (Φ s 0 z').1 - (Φ s 0 z).1 = -((Φ s 0 z).1 - (Φ s 0 z').1) := (neg_sub _ _).symm
  simp only [bKernel, symmetrisedKernel, transposedKernel, pulledBackKernel, linearisedKernel,
    linearisedForceKernel, position]
  rw [hneg, tb_K_neg]
  simp only [inner_sub_left, inner_sub_right, inner_neg_right]
  ring

/-- Continuity in time of the score along a frame trajectory on `[0,t]`. -/
lemma tb_score_path_continuousOn {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovFrame 2 T f Φ) (h : PathLossProfile T f) {t : ℝ} (ht : t ≤ T) (z : Phase) :
    ContinuousOn (fun s => velocityScore f s (Φ s 0 z)) (Icc 0 t) := by
  have hsub : Icc 0 t ⊆ profileTimeInterval T := Icc_subset_Icc_right (by linarith)
  have hc : ContinuousOn (fun s => Φ s 0 z) (Icc 0 t) := fun s hs =>
    (tb_flow_deriv hΦ h ht z s hs).continuousWithinAt
  have hmap : ContinuousOn (fun s : ℝ => (s, Φ s 0 z)) (Icc 0 t) :=
    continuousOn_id.prodMk hc
  have hmaps : MapsTo (fun s : ℝ => (s, Φ s 0 z)) (Icc 0 t) (profileTimeInterval T ×ˢ univ) :=
    fun s hs => ⟨hsub hs, mem_univ _⟩
  exact (tb_score_continuousOn h).comp hmap hmaps

/-- The field term along a frame trajectory is interval integrable on `[0,t]`. -/
lemma tb_E_integrable {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovFrame 2 T f Φ) (h : PathLossProfile T f) {t : ℝ} (ht : t ≤ T) (ht0 : 0 ≤ t)
    {Cψ CE : ℝ} (hCψ : ∀ u ∈ profileTimeInterval T, ∀ q : Phase, ‖velocityScore f u q‖ ≤ Cψ)
    (hCE : ∀ u ∈ profileTimeInterval T, ∀ x : Pos, ‖rieszField 2 f u x‖ ≤ CE) (z : Phase) :
    IntervalIntegrable (fun s => ⟪velocityScore f s (Φ s 0 z),
      rieszField 2 f s ((Φ s 0 z).1)⟫_ℝ) volume 0 t := by
  have hsubI : Icc 0 t ⊆ profileTimeInterval T := Icc_subset_Icc_right (by linarith)
  -- the field term is a within-derivative of the velocity component
  have hderiv : ∀ s ∈ Icc 0 t, derivWithin (fun u => (Φ u 0 z).2) (Ici s) s =
      rieszField 2 f s ((Φ s 0 z).1) := by
    intro s hs
    have hsI : s ∈ profileTimeInterval T := hsubI hs
    have hd : HasDerivWithinAt (fun u => (Φ u 0 z).2) (rieszField 2 f s ((Φ s 0 z).1))
        (profileTimeInterval T) s :=
      tb_snd_hasDerivWithinAt (hΦ.characteristics.deriv s hsI 0 (tb_zero_mem h.hT) z)
    have hnhds : profileTimeInterval T ∈ 𝓝[Ici s] s := by
      apply Filter.mem_of_superset (Icc_mem_nhdsGE (show s < T + 1 by linarith [hs.2]))
      exact Icc_subset_Icc_left hs.1
    exact (hd.mono_of_mem_nhdsWithin hnhds).derivWithin (uniqueDiffWithinAt_Ici s)
  have hψc := tb_score_path_continuousOn hΦ h ht z
  have hUI : uIoc (0 : ℝ) t = Ioc 0 t := uIoc_of_le ht0
  have hψm : AEStronglyMeasurable (fun s => velocityScore f s (Φ s 0 z))
      (volume.restrict (uIoc (0 : ℝ) t)) := by
    rw [hUI]
    exact hψc.mono (Ioc_subset_Icc_self.trans le_rfl) |>.aestronglyMeasurable measurableSet_Ioc
  have hdm : Measurable (fun s => derivWithin (fun u => (Φ u 0 z).2) (Ici s) s) :=
    measurable_derivWithin_Ici (fun u => (Φ u 0 z).2)
  have hFm : AEStronglyMeasurable (fun s => ⟪velocityScore f s (Φ s 0 z),
      derivWithin (fun u => (Φ u 0 z).2) (Ici s) s⟫_ℝ) (volume.restrict (uIoc (0 : ℝ) t)) :=
    hψm.inner hdm.aestronglyMeasurable
  have hEq : (fun s => ⟪velocityScore f s (Φ s 0 z), derivWithin (fun u => (Φ u 0 z).2) (Ici s) s⟫_ℝ)
      =ᵐ[volume.restrict (uIoc (0 : ℝ) t)] (fun s => ⟪velocityScore f s (Φ s 0 z),
        rieszField 2 f s ((Φ s 0 z).1)⟫_ℝ) := by
    apply ae_restrict_of_forall_mem measurableSet_uIoc
    intro s hs
    dsimp only
    rw [hderiv s (by rw [hUI] at hs; exact Ioc_subset_Icc_self hs)]
  have hgm : AEStronglyMeasurable (fun s => ⟪velocityScore f s (Φ s 0 z),
      rieszField 2 f s ((Φ s 0 z).1)⟫_ℝ) (volume.restrict (uIoc (0 : ℝ) t)) :=
    hFm.congr hEq
  have hbound : ∀ᵐ s ∂(volume.restrict (uIoc (0 : ℝ) t)),
      ‖⟪velocityScore f s (Φ s 0 z), rieszField 2 f s ((Φ s 0 z).1)⟫_ℝ‖ ≤ Cψ * CE := by
    apply ae_restrict_of_forall_mem measurableSet_uIoc
    intro s hs
    rw [hUI] at hs
    have hsI : s ∈ profileTimeInterval T := hsubI (Ioc_subset_Icc_self hs)
    have h2 := hCψ s hsI (Φ s 0 z)
    have h3 := hCE s hsI ((Φ s 0 z).1)
    have h4 : ‖velocityScore f s (Φ s 0 z)‖ * ‖rieszField 2 f s ((Φ s 0 z).1)‖ ≤ Cψ * CE :=
      mul_le_mul h2 h3 (norm_nonneg _) (le_trans (norm_nonneg _) h2)
    have h5 := abs_real_inner_le_norm (velocityScore f s (Φ s 0 z))
      (rieszField 2 f s ((Φ s 0 z).1))
    rw [Real.norm_eq_abs]
    linarith
  exact IntervalIntegrable.mono_fun' (intervalIntegrable_const) hgm hbound

/-- The encounter states: the position and velocity conditions at time `σ`. -/
def tbStates (x₀ v v' e : Pos) (δ r : ℝ) : Set (Phase × Phase) :=
  {p | ‖p.1 - (x₀, v)‖ ≤ δ ∧ ‖p.2.2 - v'‖ ≤ δ ∧ ‖p.1.1 - p.2.1 - r • e‖ ≤ δ * r}

/-- Field term bound: `|⟪ψ, E⟫| ≤ C_ψ C_E`. -/
lemma tb_field_term_bound {T : ℝ} {f : ℝ → Phase → ℝ} {Cψ CE : ℝ}
    (hCψ : ∀ u ∈ profileTimeInterval T, ∀ q : Phase, ‖velocityScore f u q‖ ≤ Cψ)
    (hCE : ∀ u ∈ profileTimeInterval T, ∀ x : Pos, ‖rieszField 2 f u x‖ ≤ CE)
    {u : ℝ} (hu : u ∈ profileTimeInterval T) (q : Phase) :
    ‖⟪velocityScore f u q, rieszField 2 f u q.1⟫_ℝ‖ ≤ Cψ * CE := by
  have h2 := hCψ u hu q
  have h3 := hCE u hu q.1
  have h4 : ‖velocityScore f u q‖ * ‖rieszField 2 f u q.1‖ ≤ Cψ * CE :=
    mul_le_mul h2 h3 (norm_nonneg _) (le_trans (norm_nonneg _) h2)
  have h5 := abs_real_inner_le_norm (velocityScore f u q) (rieszField 2 f u q.1)
  rw [Real.norm_eq_abs]
  linarith

/-- The state conditions at `σ` give the velocity and separation bounds used below. -/
lemma tb_states_bounds {x₀ v v' e : Pos} {δ r : ℝ} (he : ‖e‖ = 1) (hr : 0 ≤ r)
    (hδ : δ ≤ 1) {P P' : Phase} (hst : (P, P') ∈ tbStates x₀ v v' e δ r) :
    ‖P.2 - v‖ ≤ δ ∧ ‖P'.2 - v'‖ ≤ δ ∧ ‖P.1 - P'.1 - r • e‖ ≤ δ * r ∧
      ‖P' - (x₀, v')‖ ≤ δ + 2 * r := by
  obtain ⟨h1, h2, h3⟩ := hst
  have h1' : ‖P - (x₀, v)‖ ≤ δ := h1
  have h2' : ‖P'.2 - v'‖ ≤ δ := h2
  have h3' : ‖P.1 - P'.1 - r • e‖ ≤ δ * r := h3
  have hP2 : ‖P.2 - v‖ ≤ δ := le_trans (by simpa using norm_snd_le (P - (x₀, v))) h1'
  have hPx : ‖P.1 - x₀‖ ≤ δ := le_trans (by simpa using norm_fst_le (P - (x₀, v))) h1'
  have hre : ‖r • e‖ = r := by rw [norm_smul, he, Real.norm_eq_abs, abs_of_nonneg hr, mul_one]
  have hfst : ‖P'.1 - x₀‖ ≤ δ + 2 * r := by
    have eq : P'.1 - x₀ = -(P.1 - P'.1 - r • e) + (P.1 - x₀) - r • e := by abel
    rw [eq]
    have n1 := norm_sub_le (-(P.1 - P'.1 - r • e) + (P.1 - x₀)) (r • e)
    have n2 := norm_add_le (-(P.1 - P'.1 - r • e)) (P.1 - x₀)
    rw [norm_neg] at n2
    have hδr : δ * r ≤ r := by nlinarith
    linarith
  refine ⟨hP2, h2', h3', ?_⟩
  rw [Prod.norm_def]
  apply max_le
  · simpa using hfst
  · have : (P' - (x₀, v')).2 = P'.2 - v' := rfl
    rw [this]
    linarith

/-- Flow continuity in time on `[0,t]` for a fixed phase. -/
lemma tb_flow_continuousOn {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovFrame 2 T f Φ) (h : PathLossProfile T f) {t : ℝ} (ht : t ≤ T) (z : Phase) :
    ContinuousOn (fun s => Φ s 0 z) (Icc 0 t) :=
  fun s hs => (tb_flow_deriv hΦ h ht z s hs).continuousWithinAt

/-- The frame flow is uniformly Lipschitz in the initial phase on `[0,T+1]` (copy of
`rk_flow_dist_le` for a `PathLossProfile`). -/
lemma tb_flow_lip {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (h : PathLossProfile T f) (hΦ : IsVlasovFrame 2 T f Φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
      dist (Φ t 0 z) (Φ t 0 z') ≤ M * dist z z' := by
  obtain ⟨L, hL0, hL⟩ := h.field_boundedLipschitz.lipschitz
  have hC0 : 0 ≤ max 1 (2 * L) := le_max_of_le_left zero_le_one
  have hCo : ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
      ‖vlasovField 2 f t z - vlasovField 2 f t z'‖ ≤ max 1 (2 * L) * ‖z - z'‖ :=
    fun t ht z z' => RieszChaos.Proofs.rk_vlasovField_lipschitz hL0 (fun a b => hL t ht a b) z z'
  have hK : ((max 1 (2 * L)).toNNReal : ℝ) = max 1 (2 * L) := Real.coe_toNNReal _ hC0
  have hvLip : ∀ t ∈ profileTimeInterval T,
      LipschitzOnWith (max 1 (2 * L)).toNNReal (vlasovField 2 f t) univ := by
    intro t ht
    refine (LipschitzWith.of_dist_le_mul (fun x y => ?_)).lipschitzOnWith
    rw [hK, dist_eq_norm, dist_eq_norm]
    exact hCo t ht x y
  have hcont : ∀ w : Phase, ContinuousOn (fun r => Φ r 0 w) (profileTimeInterval T) := by
    intro w
    have hc := hΦ.characteristics.contDiffOn.continuousOn
    exact hc.comp (f := fun r : ℝ => (r, w))
      (continuous_id.prodMk continuous_const).continuousOn (fun r hr => ⟨hr, mem_univ _⟩)
  have hder : ∀ w : Phase, ∀ r ∈ Ico (0 : ℝ) (T + 1),
      HasDerivWithinAt (fun r => Φ r 0 w) (vlasovField 2 f r (Φ r 0 w)) (Ici r) r := by
    intro w r hr
    have hrS : r ∈ profileTimeInterval T := ⟨hr.1, hr.2.le⟩
    have h0 : (0 : ℝ) ∈ profileTimeInterval T := tb_zero_mem h.hT
    have h' := hΦ.characteristics.deriv r hrS 0 h0 w
    have hnhds : profileTimeInterval T ∈ 𝓝[Ici r] r := by
      apply Filter.mem_of_superset (Icc_mem_nhdsGE (show r < T + 1 from hr.2))
      exact Icc_subset_Icc_left hr.1
    exact h'.mono_of_mem_nhdsWithin hnhds
  refine ⟨Real.exp (max 1 (2 * L) * (T + 1)), Real.exp_nonneg _, ?_⟩
  intro t ht z z'
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := tb_zero_mem h.hT
  have ha : dist (Φ 0 0 z) (Φ 0 0 z') ≤ dist z z' := by
    rw [hΦ.characteristics.identity 0 h0 z, hΦ.characteristics.identity 0 h0 z']
  have hg := dist_le_of_trajectories_ODE_of_mem (s := fun _ => univ)
    (v := fun r => vlasovField 2 f r) (K := (max 1 (2 * L)).toNNReal) (a := 0) (b := T + 1)
    (f := fun r => Φ r 0 z) (g := fun r => Φ r 0 z') (δ := dist z z')
    (fun r hr => hvLip r ⟨hr.1, hr.2.le⟩) (hcont z) (hder z) (fun _ _ => mem_univ _)
    (hcont z') (hder z') (fun _ _ => mem_univ _) ha
  have hgt := hg t ⟨ht.1, ht.2⟩
  have hexp : Real.exp ((max 1 (2 * L)).toNNReal * (t - 0)) ≤
      Real.exp (max 1 (2 * L) * (T + 1)) := by
    apply Real.exp_le_exp.mpr
    rw [hK]
    nlinarith [ht.2, hC0]
  have hd0 : 0 ≤ dist z z' := dist_nonneg
  calc dist (Φ t 0 z) (Φ t 0 z') ≤ dist z z' * Real.exp ((max 1 (2 * L)).toNNReal * (t - 0)) := hgt
    _ ≤ dist z z' * Real.exp (max 1 (2 * L) * (T + 1)) := mul_le_mul_of_nonneg_left hexp hd0
    _ = Real.exp (max 1 (2 * L) * (T + 1)) * dist z z' := by ring

end RieszChaos

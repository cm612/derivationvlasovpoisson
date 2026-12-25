module

public import RieszChaos.ProofsB.MshPairPhi
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Pair differentiability of the triangular average (`MshPair`, the `hpd`, `hpg` inputs)

For a time-indexed kernel `β` that is jointly continuous on `[0,T+1] × Phase²`, separately
differentiable in the phase pair with jointly continuous phase derivative, the triangular
average `p_r = micTriKernel T h β Φ r` (for `r ∈ [0,T+1]`) is differentiable in the pair, with
derivative
`D p_r(W)[v] = ∫_0^h (1-u/h) (D_pβ)(c_u, Φ_{c_u,r}W)[(D_zΦ_{c_u,r}(W.1) v.1, D_zΦ_{c_u,r}(W.2) v.2)] du`,
and `(r, W) ↦ D p_r(W)` is jointly continuous on `[0,T+1] × Phase²`.

Times are clamped (`micClamp`), so all integrands are globally continuous in `(r, W, u)`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

/-- The integrand of the triangular average, with the start time clamped. -/
noncomputable def mshF (T h : ℝ) (β : ℝ → Phase → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (r : ℝ) (x : Phase × Phase) (u : ℝ) : ℝ :=
  (1 - u / h) * β (micClamp T (r + u)) (Φ (micClamp T (r + u)) (micClamp T r) x.1)
    (Φ (micClamp T (r + u)) (micClamp T r) x.2)

/-- The applied phase derivative of the integrand `mshF`. -/
noncomputable def mshDv (T h : ℝ) (β : ℝ → Phase → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (r : ℝ) (x : Phase × Phase) (u : ℝ) (v : Phase × Phase) : ℝ :=
  (1 - u / h) * fderiv ℝ (fun q : Phase × Phase => β (micClamp T (r + u)) q.1 q.2)
    (Φ (micClamp T (r + u)) (micClamp T r) x.1, Φ (micClamp T (r + u)) (micClamp T r) x.2)
    (fderiv ℝ (fun z : Phase => Φ (micClamp T (r + u)) (micClamp T r) z) x.1 v.1,
      fderiv ℝ (fun z : Phase => Φ (micClamp T (r + u)) (micClamp T r) z) x.2 v.2)

lemma mshF_eq_micTri {T h : ℝ} {β : ℝ → Phase → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {r : ℝ} (hr : r ∈ profileTimeInterval T) (x : Phase × Phase) :
    micTriKernel T h β Φ r x.1 x.2 = ∫ u in (0 : ℝ)..h, mshF T h β Φ r x u := by
  simp only [micTriKernel, mshF, micClamp_of_mem hr]

/-- Global joint continuity of the integrand in `(r, x, u)`. -/
lemma mshF_continuous {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {β : ℝ → Phase → Phase → ℝ} (hT : 0 < T) (hframe : IsVlasovFrame α T f Φ) (h : ℝ)
    (hβc : ContinuousOn (fun w : ℝ × Phase × Phase => β w.1 w.2.1 w.2.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase)))) :
    Continuous (fun q : ℝ × (Phase × Phase) × ℝ => mshF T h β Φ q.1 q.2.1 q.2.2) := by
  have hc : Continuous (fun q : ℝ × (Phase × Phase) × ℝ => micClamp T (q.1 + q.2.2)) :=
    (micClamp_continuous T).comp (continuous_fst.add (continuous_snd.comp continuous_snd))
  have hr' : Continuous (fun q : ℝ × (Phase × Phase) × ℝ => micClamp T q.1) :=
    (micClamp_continuous T).comp continuous_fst
  have hΦ := msh_Phi3_continuousOn hframe
  have hPA : ContinuousOn (fun q : ℝ × (Phase × Phase) × ℝ =>
      Φ (micClamp T (q.1 + q.2.2)) (micClamp T q.1) q.2.1.1) univ :=
    hΦ.comp (f := fun q : ℝ × (Phase × Phase) × ℝ =>
      ((micClamp T (q.1 + q.2.2), micClamp T q.1, q.2.1.1) : ℝ × ℝ × Phase))
      (hc.prodMk (hr'.prodMk (continuous_fst.comp (continuous_fst.comp continuous_snd)))).continuousOn
      (fun q _ => ⟨micClamp_mem hT _, micClamp_mem hT _, mem_univ _⟩)
  have hPB : ContinuousOn (fun q : ℝ × (Phase × Phase) × ℝ =>
      Φ (micClamp T (q.1 + q.2.2)) (micClamp T q.1) q.2.1.2) univ :=
    hΦ.comp (f := fun q : ℝ × (Phase × Phase) × ℝ =>
      ((micClamp T (q.1 + q.2.2), micClamp T q.1, q.2.1.2) : ℝ × ℝ × Phase))
      (hc.prodMk (hr'.prodMk (continuous_snd.comp (continuous_fst.comp continuous_snd)))).continuousOn
      (fun q _ => ⟨micClamp_mem hT _, micClamp_mem hT _, mem_univ _⟩)
  have hB : ContinuousOn (fun q : ℝ × (Phase × Phase) × ℝ =>
      β (micClamp T (q.1 + q.2.2)) (Φ (micClamp T (q.1 + q.2.2)) (micClamp T q.1) q.2.1.1)
        (Φ (micClamp T (q.1 + q.2.2)) (micClamp T q.1) q.2.1.2)) univ :=
    hβc.comp (f := fun q : ℝ × (Phase × Phase) × ℝ =>
      ((micClamp T (q.1 + q.2.2), (Φ (micClamp T (q.1 + q.2.2)) (micClamp T q.1) q.2.1.1,
        Φ (micClamp T (q.1 + q.2.2)) (micClamp T q.1) q.2.1.2)) : ℝ × Phase × Phase))
      (hc.continuousOn.prodMk (hPA.prodMk hPB))
      (fun q _ => ⟨micClamp_mem hT _, mem_univ _⟩)
  have hfac : Continuous (fun q : ℝ × (Phase × Phase) × ℝ => 1 - q.2.2 / h) := by
    fun_prop
  exact continuousOn_univ.mp (hfac.continuousOn.mul hB)

/-- Global joint continuity of the applied phase derivative of the integrand. -/
lemma mshDv_continuous {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {β : ℝ → Phase → Phase → ℝ} (hT : 0 < T) (hframe : IsVlasovFrame α T f Φ) (h : ℝ)
    (hβpg : ContinuousOn (fun w : ℝ × Phase × Phase =>
        fderiv ℝ (fun q : Phase × Phase => β w.1 q.1 q.2) w.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    (v : Phase × Phase) :
    Continuous (fun q : ℝ × (Phase × Phase) × ℝ => mshDv T h β Φ q.1 q.2.1 q.2.2 v) := by
  have hc : Continuous (fun q : ℝ × (Phase × Phase) × ℝ => micClamp T (q.1 + q.2.2)) :=
    (micClamp_continuous T).comp (continuous_fst.add (continuous_snd.comp continuous_snd))
  have hr' : Continuous (fun q : ℝ × (Phase × Phase) × ℝ => micClamp T q.1) :=
    (micClamp_continuous T).comp continuous_fst
  have hxA : Continuous (fun q : ℝ × (Phase × Phase) × ℝ => q.2.1.1) :=
    continuous_fst.comp (continuous_fst.comp continuous_snd)
  have hxB : Continuous (fun q : ℝ × (Phase × Phase) × ℝ => q.2.1.2) :=
    continuous_snd.comp (continuous_fst.comp continuous_snd)
  have hΦ := msh_Phi3_continuousOn hframe
  have hPA : ContinuousOn (fun q : ℝ × (Phase × Phase) × ℝ =>
      Φ (micClamp T (q.1 + q.2.2)) (micClamp T q.1) q.2.1.1) univ :=
    hΦ.comp (f := fun q : ℝ × (Phase × Phase) × ℝ =>
      ((micClamp T (q.1 + q.2.2), micClamp T q.1, q.2.1.1) : ℝ × ℝ × Phase))
      (hc.prodMk (hr'.prodMk hxA)).continuousOn
      (fun q _ => ⟨micClamp_mem hT _, micClamp_mem hT _, mem_univ _⟩)
  have hPB : ContinuousOn (fun q : ℝ × (Phase × Phase) × ℝ =>
      Φ (micClamp T (q.1 + q.2.2)) (micClamp T q.1) q.2.1.2) univ :=
    hΦ.comp (f := fun q : ℝ × (Phase × Phase) × ℝ =>
      ((micClamp T (q.1 + q.2.2), micClamp T q.1, q.2.1.2) : ℝ × ℝ × Phase))
      (hc.prodMk (hr'.prodMk hxB)).continuousOn
      (fun q _ => ⟨micClamp_mem hT _, micClamp_mem hT _, mem_univ _⟩)
  -- derivative of the flow in the phase variable, jointly continuous
  have hDΦ := msh_Phi_fderiv_cont3 hframe hT
  have hDA : ContinuousOn (fun q : ℝ × (Phase × Phase) × ℝ =>
      fderiv ℝ (fun z : Phase => Φ (micClamp T (q.1 + q.2.2)) (micClamp T q.1) z) q.2.1.1) univ :=
    hDΦ.comp (f := fun q : ℝ × (Phase × Phase) × ℝ =>
      ((micClamp T (q.1 + q.2.2), micClamp T q.1, q.2.1.1) : ℝ × ℝ × Phase))
      (hc.prodMk (hr'.prodMk hxA)).continuousOn
      (fun q _ => ⟨micClamp_mem hT _, micClamp_mem hT _, mem_univ _⟩)
  have hDB : ContinuousOn (fun q : ℝ × (Phase × Phase) × ℝ =>
      fderiv ℝ (fun z : Phase => Φ (micClamp T (q.1 + q.2.2)) (micClamp T q.1) z) q.2.1.2) univ :=
    hDΦ.comp (f := fun q : ℝ × (Phase × Phase) × ℝ =>
      ((micClamp T (q.1 + q.2.2), micClamp T q.1, q.2.1.2) : ℝ × ℝ × Phase))
      (hc.prodMk (hr'.prodMk hxB)).continuousOn
      (fun q _ => ⟨micClamp_mem hT _, micClamp_mem hT _, mem_univ _⟩)
  -- derivative of `β` in the pair
  have hK : ContinuousOn (fun q : ℝ × (Phase × Phase) × ℝ =>
      fderiv ℝ (fun y : Phase × Phase => β (micClamp T (q.1 + q.2.2)) y.1 y.2)
        (Φ (micClamp T (q.1 + q.2.2)) (micClamp T q.1) q.2.1.1,
          Φ (micClamp T (q.1 + q.2.2)) (micClamp T q.1) q.2.1.2)) univ :=
    hβpg.comp (f := fun q : ℝ × (Phase × Phase) × ℝ =>
      ((micClamp T (q.1 + q.2.2), (Φ (micClamp T (q.1 + q.2.2)) (micClamp T q.1) q.2.1.1,
        Φ (micClamp T (q.1 + q.2.2)) (micClamp T q.1) q.2.1.2)) : ℝ × Phase × Phase))
      (hc.continuousOn.prodMk (hPA.prodMk hPB))
      (fun q _ => ⟨micClamp_mem hT _, mem_univ _⟩)
  have hvec : ContinuousOn (fun q : ℝ × (Phase × Phase) × ℝ =>
      (fderiv ℝ (fun z : Phase => Φ (micClamp T (q.1 + q.2.2)) (micClamp T q.1) z) q.2.1.1 v.1,
        fderiv ℝ (fun z : Phase => Φ (micClamp T (q.1 + q.2.2)) (micClamp T q.1) z) q.2.1.2 v.2))
      univ :=
    (hDA.clm_apply continuousOn_const).prodMk (hDB.clm_apply continuousOn_const)
  have hfac : Continuous (fun q : ℝ × (Phase × Phase) × ℝ => 1 - q.2.2 / h) := by
    fun_prop
  exact continuousOn_univ.mp (hfac.continuousOn.mul (hK.clm_apply hvec))

/-- The applied derivative of the integrand in the pair. -/
lemma mshF_fderiv_apply {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {β : ℝ → Phase → Phase → ℝ} (hT : 0 < T) (hframe : IsVlasovFrame α T f Φ) (h : ℝ)
    (hβd : ∀ t ∈ profileTimeInterval T, ∀ w : Phase × Phase,
      DifferentiableAt ℝ (fun q : Phase × Phase => β t q.1 q.2) w)
    (r u : ℝ) (x v : Phase × Phase) :
    fderiv ℝ (fun y : Phase × Phase => mshF T h β Φ r y u) x v = mshDv T h β Φ r x u v := by
  have hc : micClamp T (r + u) ∈ profileTimeInterval T := micClamp_mem hT _
  have hr' : micClamp T r ∈ profileTimeInterval T := micClamp_mem hT _
  have hPd : ∀ a : Phase, HasFDerivAt (fun z : Phase => Φ (micClamp T (r + u)) (micClamp T r) z)
      (fderiv ℝ (fun z : Phase => Φ (micClamp T (r + u)) (micClamp T r) z) a) a := fun a =>
    ((msh_Phi_contDiff hframe hc hr').differentiable (by norm_num) a).hasFDerivAt
  have hG : HasFDerivAt (fun y : Phase × Phase =>
      (Φ (micClamp T (r + u)) (micClamp T r) y.1, Φ (micClamp T (r + u)) (micClamp T r) y.2))
      (((fderiv ℝ (fun z : Phase => Φ (micClamp T (r + u)) (micClamp T r) z) x.1).comp
        (ContinuousLinearMap.fst ℝ Phase Phase)).prod
      ((fderiv ℝ (fun z : Phase => Φ (micClamp T (r + u)) (micClamp T r) z) x.2).comp
        (ContinuousLinearMap.snd ℝ Phase Phase))) x :=
    ((hPd x.1).comp x hasFDerivAt_fst).prodMk ((hPd x.2).comp x hasFDerivAt_snd)
  have hB := (hβd _ hc (Φ (micClamp T (r + u)) (micClamp T r) x.1,
    Φ (micClamp T (r + u)) (micClamp T r) x.2)).hasFDerivAt
  have hfull := (hB.comp x hG).const_mul (1 - u / h)
  have key : fderiv ℝ (fun y : Phase × Phase => mshF T h β Φ r y u) x =
      (1 - u / h) • ((fderiv ℝ (fun q : Phase × Phase => β (micClamp T (r + u)) q.1 q.2)
        (Φ (micClamp T (r + u)) (micClamp T r) x.1,
          Φ (micClamp T (r + u)) (micClamp T r) x.2)).comp
        (((fderiv ℝ (fun z : Phase => Φ (micClamp T (r + u)) (micClamp T r) z) x.1).comp
          (ContinuousLinearMap.fst ℝ Phase Phase)).prod
        ((fderiv ℝ (fun z : Phase => Φ (micClamp T (r + u)) (micClamp T r) z) x.2).comp
          (ContinuousLinearMap.snd ℝ Phase Phase)))) :=
    hfull.fderiv
  rw [key]
  simp only [mshDv]
  rfl


/-- Differentiability of the integrand in the pair, for every clamped start time. -/
lemma mshF_differentiableAt {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {β : ℝ → Phase → Phase → ℝ} (hT : 0 < T) (hframe : IsVlasovFrame α T f Φ) (h : ℝ)
    (hβd : ∀ t ∈ profileTimeInterval T, ∀ w : Phase × Phase,
      DifferentiableAt ℝ (fun q : Phase × Phase => β t q.1 q.2) w)
    (r u : ℝ) (x : Phase × Phase) :
    DifferentiableAt ℝ (fun y : Phase × Phase => mshF T h β Φ r y u) x := by
  have hc : micClamp T (r + u) ∈ profileTimeInterval T := micClamp_mem hT _
  have hr' : micClamp T r ∈ profileTimeInterval T := micClamp_mem hT _
  have hPd : ∀ a : Phase, DifferentiableAt ℝ (fun z : Phase => Φ (micClamp T (r + u)) (micClamp T r) z) a :=
    fun a => ((msh_Phi_contDiff hframe hc hr').differentiable (by norm_num) a)
  have hG : DifferentiableAt ℝ (fun y : Phase × Phase =>
      (Φ (micClamp T (r + u)) (micClamp T r) y.1, Φ (micClamp T (r + u)) (micClamp T r) y.2)) x :=
    (hPd x.1).comp x differentiableAt_fst |>.prodMk ((hPd x.2).comp x differentiableAt_snd)
  have hB := hβd _ hc (Φ (micClamp T (r + u)) (micClamp T r) x.1,
    Φ (micClamp T (r + u)) (micClamp T r) x.2)
  exact ((hB.comp x hG).const_mul (1 - u / h))

/-- The triangular integrand is continuous on the interval as a function of `u`, applied to a
vector, which gives interval integrability of the derivative. -/
lemma mshInt_hasFDerivAt {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {β : ℝ → Phase → Phase → ℝ} (hT : 0 < T) (hframe : IsVlasovFrame α T f Φ) {h : ℝ}
    (hβc : ContinuousOn (fun w : ℝ × Phase × Phase => β w.1 w.2.1 w.2.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    (hβd : ∀ t ∈ profileTimeInterval T, ∀ w : Phase × Phase,
      DifferentiableAt ℝ (fun q : Phase × Phase => β t q.1 q.2) w)
    (hβpg : ContinuousOn (fun w : ℝ × Phase × Phase =>
        fderiv ℝ (fun q : Phase × Phase => β w.1 q.1 q.2) w.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    (r : ℝ) (x : Phase × Phase) :
    HasFDerivAt (fun y : Phase × Phase => ∫ u in (0 : ℝ)..h, mshF T h β Φ r y u)
      (∫ u in (0 : ℝ)..h, fderiv ℝ (fun y : Phase × Phase => mshF T h β Φ r y u) x) x := by
  refine intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (u := univ) univ_mem
    (a := 0) (b := h) ?_ ?_ ?_
  · exact ((mshF_continuous hT hframe h hβc).comp
      (continuous_const.prodMk continuous_id)).continuousOn
  · intro t _
    exact fun y _ => (mshF_differentiableAt hT hframe h hβd r t y).differentiableWithinAt
  · rw [continuousOn_clm_apply]
    intro v
    have hc := ((mshDv_continuous hT hframe h hβpg v).comp
      (f := fun p : (Phase × Phase) × ℝ => ((r, p.1, p.2) : ℝ × (Phase × Phase) × ℝ))
      (continuous_const.prodMk continuous_id)).continuousOn (s := univ)
    exact (hc.congr (fun p _ => mshF_fderiv_apply hT hframe h hβd r p.2 p.1 v)).mono
      (subset_univ _)

/-- The derivative of the integrated integrand, applied to a vector, is the integral of the
applied derivative. -/
lemma mshInt_fderiv_apply {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {β : ℝ → Phase → Phase → ℝ} (hT : 0 < T) (hframe : IsVlasovFrame α T f Φ) {h : ℝ}
    (_hh : 0 < h)
    (hβc : ContinuousOn (fun w : ℝ × Phase × Phase => β w.1 w.2.1 w.2.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    (hβd : ∀ t ∈ profileTimeInterval T, ∀ w : Phase × Phase,
      DifferentiableAt ℝ (fun q : Phase × Phase => β t q.1 q.2) w)
    (hβpg : ContinuousOn (fun w : ℝ × Phase × Phase =>
        fderiv ℝ (fun q : Phase × Phase => β w.1 q.1 q.2) w.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    (r : ℝ) (x v : Phase × Phase) :
    fderiv ℝ (fun y : Phase × Phase => ∫ u in (0 : ℝ)..h, mshF T h β Φ r y u) x v =
      ∫ u in (0 : ℝ)..h, mshDv T h β Φ r x u v := by
  rw [(mshInt_hasFDerivAt hT hframe hβc hβd hβpg r x).fderiv]
  have hint : IntervalIntegrable
      (fun u : ℝ => fderiv ℝ (fun y : Phase × Phase => mshF T h β Φ r y u) x) volume 0 h := by
    apply ContinuousOn.intervalIntegrable
    rw [continuousOn_clm_apply]
    intro w
    have hc := ((mshDv_continuous hT hframe h hβpg w).comp
      (f := fun u : ℝ => ((r, x, u) : ℝ × (Phase × Phase) × ℝ))
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))).continuousOn
      (s := uIcc 0 h)
    exact hc.congr (fun u _ => mshF_fderiv_apply hT hframe h hβd r u x w)
  have e := ContinuousLinearMap.intervalIntegral_comp_comm (ContinuousLinearMap.apply ℝ ℝ v) hint
  exact e.symm.trans (intervalIntegral.integral_congr (fun u _ => mshF_fderiv_apply hT hframe h hβd r u x v))

/-- Differentiability of the triangular average in the phase pair (`hpd`, shell-free form). -/
lemma msh_micTri_differentiableAt {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {β : ℝ → Phase → Phase → ℝ} (hT : 0 < T) (hframe : IsVlasovFrame α T f Φ) {h : ℝ}
    (_hh : 0 < h)
    (hβc : ContinuousOn (fun w : ℝ × Phase × Phase => β w.1 w.2.1 w.2.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    (hβd : ∀ t ∈ profileTimeInterval T, ∀ w : Phase × Phase,
      DifferentiableAt ℝ (fun q : Phase × Phase => β t q.1 q.2) w)
    (hβpg : ContinuousOn (fun w : ℝ × Phase × Phase =>
        fderiv ℝ (fun q : Phase × Phase => β w.1 q.1 q.2) w.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    {r : ℝ} (hr : r ∈ profileTimeInterval T) (w : Phase × Phase) :
    DifferentiableAt ℝ (fun q : Phase × Phase => micTriKernel T h β Φ r q.1 q.2) w := by
  have e : (fun q : Phase × Phase => micTriKernel T h β Φ r q.1 q.2) =
      fun y => ∫ u in (0 : ℝ)..h, mshF T h β Φ r y u :=
    funext fun y => mshF_eq_micTri hr y
  rw [e]
  exact (mshInt_hasFDerivAt hT hframe hβc hβd hβpg r w).differentiableAt

/-- Joint continuity of the pair derivative of the triangular average (`hpg`). -/
lemma msh_micTri_fderiv_continuousOn {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {β : ℝ → Phase → Phase → ℝ} (hT : 0 < T) (hframe : IsVlasovFrame α T f Φ) {h : ℝ}
    (_hh : 0 < h)
    (hβc : ContinuousOn (fun w : ℝ × Phase × Phase => β w.1 w.2.1 w.2.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    (hβd : ∀ t ∈ profileTimeInterval T, ∀ w : Phase × Phase,
      DifferentiableAt ℝ (fun q : Phase × Phase => β t q.1 q.2) w)
    (hβpg : ContinuousOn (fun w : ℝ × Phase × Phase =>
        fderiv ℝ (fun q : Phase × Phase => β w.1 q.1 q.2) w.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase)))) :
    ContinuousOn (fun w : ℝ × Phase × Phase =>
        fderiv ℝ (fun q : Phase × Phase => micTriKernel T h β Φ w.1 q.1 q.2) w.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) := by
  rw [continuousOn_clm_apply]
  intro v
  have hI : Continuous (fun w : ℝ × (Phase × Phase) =>
      ∫ u in (0 : ℝ)..h, mshDv T h β Φ w.1 w.2 u v) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun w : ℝ × (Phase × Phase) => fun u : ℝ => mshDv T h β Φ w.1 w.2 u v)
      ?_ 0 h
    have hm : Continuous (fun p : (ℝ × (Phase × Phase)) × ℝ =>
        ((p.1.1, p.1.2, p.2) : ℝ × (Phase × Phase) × ℝ)) :=
      (continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    exact (mshDv_continuous hT hframe h hβpg v).comp hm
  refine (hI.continuousOn (s := profileTimeInterval T ×ˢ (univ : Set (Phase × Phase)))).congr ?_
  intro w hw
  have e : (fun q : Phase × Phase => micTriKernel T h β Φ w.1 q.1 q.2) =
      fun y => ∫ u in (0 : ℝ)..h, mshF T h β Φ w.1 y u :=
    funext fun y => mshF_eq_micTri hw.1 y
  dsimp only
  rw [e]
  exact mshInt_fderiv_apply hT hframe _hh hβc hβd hβpg w.1 w.2 v

end RieszChaos.ProofsB

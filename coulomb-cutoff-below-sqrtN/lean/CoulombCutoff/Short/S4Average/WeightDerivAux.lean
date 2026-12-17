module

public import CoulombCutoff.Infra.VP.BoundsParts.FlowTools
public import CoulombCutoff.Infra.VP.BoundsParts.StagesAux
public import CoulombCutoff.Infra.VP.Characteristics
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Derivative of the weights: `C¹` calculus of the characteristics

Auxiliary to `WeightDeriv.lean` (rev4 L636-645, node A.S4.14); no statement of the paper is
realised here.  The paper uses without comment that the characteristics `φ_{r,c}(z)` of the
`C¹` field `(v, E_r(x))` are `C¹` in `(r, c, z)`.  Here:

* `vlasovFlow_fderiv_data`: for a field `G` jointly continuous, `C¹` in `x` with `∇ₓG` jointly
  continuous and bounded, the flow of `(v, G)` has `∇ψ_{r,c}(z)` continuous in `r`, bounded by
  `e^{(1+K)|r-c|}`, and its position part on a velocity perturbation `(0, w)` is
  `≤ |r - c| e^{(1+K)|r-c|} |w|` (variation equation `Ẋ = V`);
* `CharC1Data`: the local `C¹` data of `φ` on a time window and a ball, obtained from the flow of
  the time-clamped field when `∇E` is bounded on the window (`charC1Data_of_fderiv_bound`, used
  with `eq:bounds`), and in general from the flow of the clamped field cut off smoothly outside a
  large ball (`charC1Data_local`; a classical solution has `∇E` only locally bounded);
* `IsVlasovCharacteristic.time_taylor` and `IsVlasovCharacteristic.hasDerivAt_path`: the chain
  rule `d/ds φ_{t+s+σ, t+s}(Y_s) = V(t+s+σ, φ) + ∇φ (Ẏ_s - V(t+s, Y_s))`, from the group law,
  differentiability of `φ_{r,c}` in `z` and continuity of the field (no differentiability of `φ`
  in the starting time is assumed: it is a consequence).

Main declarations: `vlasovFlow_fderiv_data`, `CharC1Data`, `charC1Data_of_fderiv_bound`,
`charC1Data_local`, `IsVlasovCharacteristic.hasDerivAt_path`.
-/

@[expose] public section

namespace CoulombCutoff

open Set Filter Topology

/-- `|ρ - a| < δ` for `ρ` between `c` and `r` when `|c - a|, |r - a| < δ`. -/
theorem abs_sub_lt_of_mem_uIcc {a c r ρ δ : ℝ} (hc : |c - a| < δ) (hr : |r - a| < δ)
    (hρ : ρ ∈ uIcc c r) : |ρ - a| < δ := by
  rw [mem_uIcc] at hρ
  rw [abs_lt] at hc hr ⊢
  rcases hρ with h | h
  · exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- The norm of a pure velocity vector `(0, w)` is `|w|`. -/
theorem norm_zero_prod (w : Pos) : ‖((0 : Pos), w)‖ = ‖w‖ := by
  rw [Prod.norm_def, norm_zero]; exact max_eq_right (norm_nonneg _)

section Generic

variable {G : ℝ → Pos → Pos}

/-- Hypotheses of `FlowTools` for the Vlasov field `(v, G)` of a field `G` jointly continuous,
differentiable in `x` with `∇ₓG` jointly continuous and bounded by `K`. -/
theorem vlasovField_flowHyp (hGc : Continuous fun p : ℝ × Pos => G p.1 p.2)
    (hGd : ∀ τ, Differentiable ℝ (G τ))
    (hDG : Continuous fun p : ℝ × Pos => fderiv ℝ (G p.1) p.2) {K : ℝ}
    (hK : ∀ τ x, ‖fderiv ℝ (G τ) x‖ ≤ K) :
    Continuous (Function.uncurry (vlasovField G)) ∧ (∀ τ, Differentiable ℝ (vlasovField G τ)) ∧
      (Continuous fun p : ℝ × Phase => fderiv ℝ (vlasovField G p.1) p.2) ∧
      ∀ τ z, ‖fderiv ℝ (vlasovField G τ) z‖ ≤ 1 + K := by
  refine ⟨?_, fun τ z => (hasFDerivAt_vlasovField ((hGd τ z.1).hasFDerivAt)).differentiableAt,
    ?_, fun τ z => (norm_fderiv_vlasovField_le (hGd τ) z).trans (by linarith [hK τ z.1])⟩
  · have : Continuous fun p : ℝ × Phase => G p.1 p.2.1 :=
      hGc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    exact (continuous_snd.comp continuous_snd).prodMk this
  · have e : (fun p : ℝ × Phase => fderiv ℝ (vlasovField G p.1) p.2) =
        fun p => vlasovLinConst + vlasovLinPart (fderiv ℝ (G p.1) p.2.1) := by
      funext p; rw [fderiv_vlasovField_eq (hGd p.1)]
    rw [e]
    exact continuous_const.add (vlasovLinPart.continuous.comp
      (hDG.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))))

/-- Such a field has a global flow. -/
theorem exists_vlasovFlow_of_bound (hGc : Continuous fun p : ℝ × Pos => G p.1 p.2)
    (hGd : ∀ τ, Differentiable ℝ (G τ))
    (hDG : Continuous fun p : ℝ × Pos => fderiv ℝ (G p.1) p.2) {K : ℝ}
    (hK : ∀ τ x, ‖fderiv ℝ (G τ) x‖ ≤ K) :
    ∃ ψ : ℝ → ℝ → Phase → Phase, IsTimeDepFlow (vlasovField G) ψ := by
  obtain ⟨hFc, hFd, -, hKb⟩ := vlasovField_flowHyp hGc hGd hDG hK
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 0)
  exact exists_flow_of_lipschitz_timedep (K := ⟨1 + K, by linarith⟩) hFc
    (lipschitzWith_of_fderiv_bound_of_differentiable hFd (fun τ z => hKb τ z))

/-- `C¹` data of the flow `ψ` of `(v, G)` at `(c, z)`: `D r = ∇ψ_{r,c}(z)` is continuous in `r`,
`‖D r‖ ≤ e^{(1+K)|r-c|}` and `|(D r (0, w))_x| ≤ |r - c| e^{(1+K)|r-c|} |w|` (the variation
equation gives `d/dr (D r h)_x = (D r h)_v`). -/
theorem vlasovFlow_fderiv_data (hGc : Continuous fun p : ℝ × Pos => G p.1 p.2)
    (hGd : ∀ τ, Differentiable ℝ (G τ))
    (hDG : Continuous fun p : ℝ × Pos => fderiv ℝ (G p.1) p.2) {K : ℝ}
    (hK : ∀ τ x, ‖fderiv ℝ (G τ) x‖ ≤ K)
    {ψ : ℝ → ℝ → Phase → Phase} (hψ : IsTimeDepFlow (vlasovField G) ψ) (c : ℝ) (z : Phase) :
    ∃ D : ℝ → Phase →L[ℝ] Phase, Continuous D ∧ (∀ r, HasFDerivAt (ψ r c) (D r) z) ∧
      (∀ r, ‖D r‖ ≤ Real.exp ((1 + K) * |r - c|)) ∧
      ∀ r (w : Pos), ‖(D r (0, w)).1‖ ≤ |r - c| * Real.exp ((1 + K) * |r - c|) * ‖w‖ := by
  obtain ⟨hFc, hFd, hDF, hKb⟩ := vlasovField_flowHyp hGc hGd hDG hK
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 0)
  obtain ⟨K', hK'⟩ : ∃ K' : NNReal, (K' : ℝ) = 1 + K := ⟨⟨1 + K, by linarith⟩, rfl⟩
  have hKb' : ∀ τ z, ‖fderiv ℝ (vlasovField G τ) z‖ ≤ K' := fun τ z => by rw [hK']; exact hKb τ z
  obtain ⟨D, hD0, hD, hFD⟩ := flow_hasFDerivAt_variation_of_continuous hFc hFd hDF hKb' hψ c z
  have hnorm : ∀ r, ‖D r‖ ≤ Real.exp ((1 + K) * |r - c|) := fun r => by
    rw [← (hFD r).fderiv, ← hK']
    exact norm_flow_fderiv_le_of_continuous hFc hFd hDF hKb' hψ r c z
  refine ⟨D, continuous_iff_continuousAt.2 fun r => (hD r).continuousAt, hFD, hnorm, ?_⟩
  intro r w
  have hX : ∀ ρ, HasDerivAt (fun ρ => (D ρ (0, w)).1) (D ρ (0, w)).2 ρ := by
    intro ρ
    have h1 : HasDerivAt (fun ρ => D ρ (0, w))
        (((fderiv ℝ (vlasovField G ρ) (ψ ρ c z)).comp (D ρ)) (0, w)) ρ :=
      (ContinuousLinearMap.apply ℝ Phase ((0 : Pos), w)).hasFDerivAt.comp_hasDerivAt ρ (hD ρ)
    have h2 : HasDerivAt (fun ρ => (D ρ (0, w)).1)
        (((fderiv ℝ (vlasovField G ρ) (ψ ρ c z)).comp (D ρ)) (0, w)).1 ρ :=
      HasFDerivAt.comp_hasDerivAt (l := Prod.fst) (l' := ContinuousLinearMap.fst ℝ Pos Pos) ρ
        hasFDerivAt_fst h1
    have e : (((fderiv ℝ (vlasovField G ρ) (ψ ρ c z)).comp (D ρ)) (0, w)).1 = (D ρ (0, w)).2 := by
      rw [ContinuousLinearMap.comp_apply, fderiv_vlasovField_eq (hGd ρ)]
      simp [vlasovLinConst_apply, vlasovLinPart_apply]
    rwa [e] at h2
  have hb : ∀ ρ ∈ uIcc c r, ‖(D ρ (0, w)).2‖ ≤ Real.exp ((1 + K) * |r - c|) * ‖w‖ := by
    intro ρ hρ
    have h1 : |ρ - c| ≤ |r - c| := abs_sub_left_of_mem_uIcc hρ
    calc ‖(D ρ (0, w)).2‖ ≤ ‖D ρ (0, w)‖ := norm_snd_le _
      _ ≤ ‖D ρ‖ * ‖((0 : Pos), w)‖ := (D ρ).le_opNorm _
      _ ≤ Real.exp ((1 + K) * |r - c|) * ‖w‖ := by
          rw [norm_zero_prod]
          refine mul_le_mul_of_nonneg_right ((hnorm ρ).trans ?_) (norm_nonneg _)
          exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h1 (by linarith))
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun ρ => (D ρ (0, w)).1) (f' := fun ρ => (D ρ (0, w)).2) (s := uIcc c r)
    (fun ρ _ => (hX ρ).hasDerivWithinAt) hb (convex_uIcc c r) left_mem_uIcc right_mem_uIcc
  have hc0 : (D c ((0 : Pos), w)).1 = 0 := by rw [hD0]; rfl
  rw [hc0, sub_zero, Real.norm_eq_abs] at this
  calc ‖(D r (0, w)).1‖ ≤ Real.exp ((1 + K) * |r - c|) * ‖w‖ * |r - c| := this
    _ = _ := by ring

end Generic

/-- Local `C¹` data of the characteristics `φ` on the time window `[a, b]` and the open ball of
radius `ρ` of phase space: `φ_{r,c}` is differentiable at `z`, `‖∇φ_{r,c}(z)‖ ≤ B`, and
`r ↦ ∇φ_{r,c}(z)` is continuous on `[a, b]`. -/
structure CharC1Data (φ : ℝ → ℝ → Phase → Phase) (a b ρ B : ℝ) : Prop where
  /-- Differentiability in the point. -/
  hasFDerivAt : ∀ r ∈ Icc a b, ∀ c ∈ Icc a b, ∀ z : Phase, ‖z‖ < ρ →
    HasFDerivAt (φ r c) (fderiv ℝ (φ r c) z) z
  /-- Bound on the derivative. -/
  norm_le : ∀ r ∈ Icc a b, ∀ c ∈ Icc a b, ∀ z : Phase, ‖z‖ < ρ → ‖fderiv ℝ (φ r c) z‖ ≤ B
  /-- Continuity of the derivative in the target time. -/
  continuousOn : ∀ c ∈ Icc a b, ∀ z : Phase, ‖z‖ < ρ →
    ContinuousOn (fun r => fderiv ℝ (φ r c) z) (Icc a b)

/-- Transfer of the `C¹` data of the flow `ψ` of `(v, G)` to a map `φ` agreeing with `ψ` near
every point of the ball, for times in `[a, b]`. -/
theorem charC1Data_of_eventuallyEq {G : ℝ → Pos → Pos}
    (hGc : Continuous fun p : ℝ × Pos => G p.1 p.2) (hGd : ∀ τ, Differentiable ℝ (G τ))
    (hDG : Continuous fun p : ℝ × Pos => fderiv ℝ (G p.1) p.2) {K : ℝ}
    (hK : ∀ τ x, ‖fderiv ℝ (G τ) x‖ ≤ K)
    {ψ : ℝ → ℝ → Phase → Phase} (hψ : IsTimeDepFlow (vlasovField G) ψ)
    {φ : ℝ → ℝ → Phase → Phase} {a b ρ : ℝ}
    (heq : ∀ r ∈ Icc a b, ∀ c ∈ Icc a b, ∀ z : Phase, ‖z‖ < ρ → φ r c =ᶠ[𝓝 z] ψ r c) :
    CharC1Data φ a b ρ (Real.exp ((1 + K) * (b - a))) ∧
      ∀ r ∈ Icc a b, ∀ c ∈ Icc a b, ∀ z : Phase, ‖z‖ < ρ → ∀ w : Pos,
        ‖(fderiv ℝ (φ r c) z (0, w)).1‖ ≤ |r - c| * Real.exp ((1 + K) * |r - c|) * ‖w‖ := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 0)
  have key : ∀ c ∈ Icc a b, ∀ z : Phase, ‖z‖ < ρ → ∃ D : ℝ → Phase →L[ℝ] Phase, Continuous D ∧
      (∀ r ∈ Icc a b, HasFDerivAt (φ r c) (D r) z ∧ fderiv ℝ (φ r c) z = D r) ∧
      (∀ r, ‖D r‖ ≤ Real.exp ((1 + K) * |r - c|)) ∧
      ∀ r (w : Pos), ‖(D r (0, w)).1‖ ≤ |r - c| * Real.exp ((1 + K) * |r - c|) * ‖w‖ := by
    intro c hc z hz
    obtain ⟨D, hDc, hFD, hn, hx⟩ := vlasovFlow_fderiv_data hGc hGd hDG hK hψ c z
    refine ⟨D, hDc, fun r hr => ?_, hn, hx⟩
    have h := (hFD r).congr_of_eventuallyEq (heq r hr c hc z hz)
    exact ⟨h, h.fderiv⟩
  have habs : ∀ r ∈ Icc a b, ∀ c ∈ Icc a b, |r - c| ≤ b - a := fun r hr c hc => by
    rw [abs_le]; constructor <;> linarith [hr.1, hr.2, hc.1, hc.2]
  refine ⟨⟨fun r hr c hc z hz => ?_, fun r hr c hc z hz => ?_, fun c hc z hz => ?_⟩, ?_⟩
  · obtain ⟨D, -, hD, -⟩ := key c hc z hz
    rw [(hD r hr).2]; exact (hD r hr).1
  · obtain ⟨D, -, hD, hn, -⟩ := key c hc z hz
    rw [(hD r hr).2]
    exact (hn r).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (habs r hr c hc)
      (by linarith)))
  · obtain ⟨D, hDc, hD, -⟩ := key c hc z hz
    exact hDc.continuousOn.congr fun r hr => (hD r hr).2
  · intro r hr c hc z hz w
    obtain ⟨D, -, hD, -, hx⟩ := key c hc z hz
    rw [(hD r hr).2]; exact hx r w

section Char

variable {ω : ℝ} {f : ℝ → Phase → ℝ}

/-- `C¹` data of the characteristics on `[a, b]` when `‖∇E_τ‖ ≤ K` there (time-clamped field;
used with `eq:bounds`), with the position bound on velocity perturbations. -/
theorem charC1Data_of_fderiv_bound (hf : IsClassicalVPSolution ω f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : IsVlasovCharacteristic ω f φ) {a b K : ℝ} (hab : a ≤ b)
    (hK : ∀ τ ∈ Icc a b, ∀ x, ‖fderiv ℝ (selfField ω f τ) x‖ ≤ K) (ρ : ℝ) :
    CharC1Data φ a b ρ (Real.exp ((1 + K) * (b - a))) ∧
      ∀ r ∈ Icc a b, ∀ c ∈ Icc a b, ∀ z : Phase, ∀ w : Pos,
        ‖(fderiv ℝ (φ r c) z (0, w)).1‖ ≤ |r - c| * Real.exp ((1 + K) * |r - c|) * ‖w‖ := by
  obtain ⟨ψ, hψ, -⟩ := hf.exists_clampedFlow hab
  have hKc : ∀ τ x, ‖fderiv ℝ (clampedSelfField ω f a b τ) x‖ ≤ K := fun τ x =>
    hK _ (clamp_mem_Icc hab τ) x
  have hlt : ∀ z : Phase, ∃ ρ' : ℝ, ‖z‖ < ρ' ∧ CharC1Data φ a b ρ' (Real.exp ((1 + K) * (b - a))) ∧
      ∀ r ∈ Icc a b, ∀ c ∈ Icc a b, ∀ w : Pos,
        ‖(fderiv ℝ (φ r c) z (0, w)).1‖ ≤ |r - c| * Real.exp ((1 + K) * |r - c|) * ‖w‖ := by
    intro z
    obtain ⟨g1, g2⟩ := charC1Data_of_eventuallyEq (ρ := ‖z‖ + 1)
      hf.continuous_clampedSelfField hf.differentiable_clampedSelfField
      hf.continuous_fderiv_clampedSelfField hKc hψ (φ := φ) (a := a) (b := b)
      (fun r hr c hc z _ => Filter.EventuallyEq.of_eq (hφ.eq_of_clampedFlow hf hψ hr hc))
    exact ⟨‖z‖ + 1, by linarith, g1, fun r hr c hc w => g2 r hr c hc z (by linarith) w⟩
  refine ⟨⟨fun r hr c hc z _ => ?_, fun r hr c hc z _ => ?_, fun c hc z _ => ?_⟩, ?_⟩
  · obtain ⟨ρ', hz, hd, -⟩ := hlt z; exact hd.hasFDerivAt r hr c hc z hz
  · obtain ⟨ρ', hz, hd, -⟩ := hlt z; exact hd.norm_le r hr c hc z hz
  · obtain ⟨ρ', hz, hd, -⟩ := hlt z; exact hd.continuousOn c hc z hz
  · intro r hr c hc z w
    obtain ⟨ρ', -, -, hx⟩ := hlt z; exact hx r hr c hc w

/-- `C¹` data of the characteristics on any window `[a, b]` and ball (no bound on `∇E` needed):
the clamped field is cut off smoothly outside a ball containing every arc that starts in the
ball of radius `ρ` at a time of `[a, b]`; the flow of the cut-off field agrees with `φ` there by
uniqueness. -/
theorem charC1Data_local (hf : IsClassicalVPSolution ω f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : IsVlasovCharacteristic ω f φ) {a b : ℝ} (hab : a ≤ b)
    (ρ : ℝ) : ∃ B : ℝ, CharC1Data φ a b ρ B := by
  obtain ⟨T', hT'⟩ : ∃ T' : ℝ, T' = max |a| |b| := ⟨_, rfl⟩
  have hT'0 : 0 ≤ T' := by rw [hT']; positivity
  have hsub : Icc a b ⊆ Icc (-T') T' := fun τ hτ => by
    rw [hT']; constructor
    · have := neg_abs_le a; have := le_max_left |a| |b|; linarith [hτ.1]
    · have := le_abs_self b; have := le_max_right |a| |b|; linarith [hτ.2]
  obtain ⟨CE, hCE0, hCE⟩ := hf.exists_bound T'
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = vlasovRadius T' CE (max ρ 0) + 1 := ⟨_, rfl⟩
  have hRad0 : 0 ≤ vlasovRadius T' CE (max ρ 0) := by
    unfold vlasovRadius; have := le_max_right ρ 0; positivity
  have hR0 : 0 < R := by linarith
  obtain ⟨β, hβR⟩ : ∃ β : ContDiffBump (0 : Pos), β.rIn = R ∧ β.rOut = R + 1 :=
    ⟨⟨R, R + 1, hR0, by linarith⟩, rfl, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ → Pos → Pos,
      G = fun τ x => β x • clampedSelfField ω f a b τ x := ⟨_, rfl⟩
  have hβc : ContDiff ℝ 1 β := β.contDiff
  have hβd : Differentiable ℝ β := hβc.differentiable one_ne_zero
  have hGc : Continuous fun p : ℝ × Pos => G p.1 p.2 := by
    rw [hG]; exact (hβc.continuous.comp continuous_snd).smul hf.continuous_clampedSelfField
  have hGd : ∀ τ, Differentiable ℝ (G τ) := fun τ => by
    rw [hG]; exact hβd.smul (hf.differentiable_clampedSelfField τ)
  have hDform : ∀ τ x, fderiv ℝ (G τ) x = β x • fderiv ℝ (clampedSelfField ω f a b τ) x +
      (fderiv ℝ β x).smulRight (clampedSelfField ω f a b τ x) := fun τ x => by
    rw [hG]; exact fderiv_smul (hβd x) (hf.differentiable_clampedSelfField τ x)
  have hDG : Continuous fun p : ℝ × Pos => fderiv ℝ (G p.1) p.2 := by
    have e : (fun p : ℝ × Pos => fderiv ℝ (G p.1) p.2) = fun p =>
        β p.2 • fderiv ℝ (clampedSelfField ω f a b p.1) p.2 +
          (fderiv ℝ β p.2).smulRight (clampedSelfField ω f a b p.1 p.2) :=
      funext fun p => hDform p.1 p.2
    rw [e]
    have h1 := hf.continuous_fderiv_clampedSelfField (a := a) (b := b)
    have h2 := hf.continuous_clampedSelfField (a := a) (b := b)
    have h3 : Continuous (fderiv ℝ β) := hβc.continuous_fderiv one_ne_zero
    have h4 : Continuous β := hβc.continuous
    fun_prop
  -- the bound on `∇ₓG`
  obtain ⟨K₁, hK₁⟩ := (isCompact_Icc (a := a) (b := b)).prod
    (isCompact_closedBall (0 : Pos) (R + 1)) |>.exists_bound_of_continuousOn
    hf.field_fderiv_continuous.continuousOn
  obtain ⟨K₂, hK₂⟩ := (hβc.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (β.hasCompactSupport.fderiv ℝ)
  have hK : ∀ τ x, ‖fderiv ℝ (G τ) x‖ ≤ max K₁ 0 + max K₂ 0 * CE := by
    intro τ x
    rw [hDform]
    have hcl := clamp_mem_Icc hab τ
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      by_cases hx : ‖x‖ ≤ R + 1
      · have h1 : ‖fderiv ℝ (clampedSelfField ω f a b τ) x‖ ≤ K₁ :=
          hK₁ (max a (min b τ), x) ⟨hcl, by simpa using hx⟩
        have h2 : ‖β x‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_of_nonneg β.nonneg]; exact β.le_one
        calc ‖β x‖ * ‖fderiv ℝ (clampedSelfField ω f a b τ) x‖ ≤ 1 * K₁ :=
              mul_le_mul h2 h1 (norm_nonneg _) zero_le_one
          _ ≤ _ := by rw [one_mul]; exact le_max_left _ _
      · have h0 : β x = 0 := β.zero_of_le_dist (by rw [hβR.2, dist_zero_right]; linarith)
        rw [h0, norm_zero, zero_mul]; exact le_max_right _ _
    · rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul ((hK₂ x).trans (le_max_left _ _)) (hCE _ (hsub hcl) x) (norm_nonneg _)
        (le_max_right _ _)
  obtain ⟨ψ, hψ⟩ := exists_vlasovFlow_of_bound hGc hGd hDG hK
  -- agreement with `φ` on the ball
  obtain ⟨hFc, hFd, -, hKb⟩ := vlasovField_flowHyp hGc hGd hDG hK
  have hK0 : 0 ≤ max K₁ 0 + max K₂ 0 * CE := (norm_nonneg _).trans (hK 0 0)
  obtain ⟨K', hK'⟩ : ∃ K' : NNReal, (K' : ℝ) = 1 + (max K₁ 0 + max K₂ 0 * CE) :=
    ⟨⟨_, by linarith⟩, rfl⟩
  have hL : ∀ τ, LipschitzWith K' (vlasovField G τ) :=
    lipschitzWith_of_fderiv_bound_of_differentiable hFd (fun τ z => by rw [hK']; exact hKb τ z)
  have hagree : ∀ r ∈ Icc a b, ∀ c ∈ Icc a b, ∀ z : Phase, ‖z‖ ≤ max ρ 0 →
      φ r c z = ψ r c z := by
    intro r hr c hc z hz
    have hbd : ∀ u ∈ Icc a b, ‖φ u c z‖ ≤ vlasovRadius T' CE (max ρ 0) := fun u hu =>
      norm_le_vlasovRadius (γ := fun u => φ u c z) (g := fun u => selfField ω f u (φ u c z).1)
        hT'0 hCE0 (fun u _ => hφ.deriv c z u) (fun u hu => hCE u hu _) (hsub hc) (hsub hu)
        (by simpa [hφ.self] using hz)
    have h1 : ∀ u ∈ Icc a b, HasDerivAt (fun u => φ u c z) (vlasovField G u (φ u c z)) u := by
      intro u hu
      have e : vlasovField G u (φ u c z) = vlasovField (selfField ω f) u (φ u c z) := by
        have hx : (φ u c z).1 ∈ Metric.closedBall (0 : Pos) β.rIn := by
          rw [Metric.mem_closedBall, dist_zero_right, hβR.1]
          linarith [norm_fst_le (φ u c z), hbd u hu]
        simp only [vlasovField, hG, β.one_of_mem_closedBall hx, one_smul,
          clampedSelfField_eq hu]
      rw [e]; exact hφ.deriv c z u
    have key := dist_le_of_solutions_Icc (F := vlasovField G) (S := univ) (K := K') (c := a)
      (d := b) (fun u _ => (hL u).lipschitzOnWith) h1 (fun _ _ => mem_univ _)
      (fun u _ => hψ.deriv c z u) (fun _ _ => mem_univ _) hc hr
    rw [hφ.self, hψ.self, dist_self, zero_mul] at key
    exact dist_le_zero.1 key
  have heq : ∀ r ∈ Icc a b, ∀ c ∈ Icc a b, ∀ z : Phase, ‖z‖ < ρ → φ r c =ᶠ[𝓝 z] ψ r c := by
    intro r hr c hc z hz
    have hopen : IsOpen {z' : Phase | ‖z'‖ < ρ} := isOpen_lt continuous_norm continuous_const
    exact Filter.eventually_of_mem (hopen.mem_nhds hz) fun z' hz' =>
      hagree r hr c hc z' (hz'.le.trans (le_max_left _ _))
  exact ⟨_, (charC1Data_of_eventuallyEq hGc hGd hDG hK hψ heq).1⟩

/-- Taylor expansion of the characteristics in time, uniformly near `(a, a, q)`:
`‖φ_{r,c}(q') - q' - (r - c) V(a, q)‖ ≤ ε |r - c|` for `r, c` near `a` and `q'` near `q`
(mean value inequality; `V(ρ, φ_{ρ,c}(q'))` is jointly continuous). -/
theorem IsVlasovCharacteristic.time_taylor (hf : IsClassicalVPSolution ω f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : IsVlasovCharacteristic ω f φ) (a : ℝ) (q : Phase)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ r c : ℝ, ∀ q' : Phase, |r - a| < δ → |c - a| < δ → ‖q' - q‖ < δ →
      ‖φ r c q' - q' - (r - c) • vlasovField (selfField ω f) a q‖ ≤ ε * |r - c| := by
  have hH : Continuous fun p : ℝ × ℝ × Phase =>
      vlasovField (selfField ω f) p.1 (φ p.1 p.2.1 p.2.2) := by
    have h1 := hφ.continuous_aux hf
    have h2 : Continuous fun p : ℝ × ℝ × Phase => selfField ω f p.1 (φ p.1 p.2.1 p.2.2).1 :=
      hf.field_continuous.comp (continuous_fst.prodMk (continuous_fst.comp h1))
    exact (continuous_snd.comp h1).prodMk h2
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hH (a, a, q) ε hε
  refine ⟨δ, hδ, fun r c q' hr hc hq => ?_⟩
  have hderiv : ∀ ρ ∈ uIcc c r, HasDerivWithinAt
      (fun ρ => φ ρ c q' - ρ • vlasovField (selfField ω f) a q)
      (vlasovField (selfField ω f) ρ (φ ρ c q') - vlasovField (selfField ω f) a q)
      (uIcc c r) ρ := by
    intro ρ _
    have h := (hφ.deriv c q' ρ).sub ((hasDerivAt_id ρ).smul_const (vlasovField (selfField ω f) a q))
    rw [one_smul] at h
    exact h.hasDerivWithinAt
  have hbound : ∀ ρ ∈ uIcc c r,
      ‖vlasovField (selfField ω f) ρ (φ ρ c q') - vlasovField (selfField ω f) a q‖ ≤ ε := by
    intro ρ hρ
    have hρa := abs_sub_lt_of_mem_uIcc hc hr hρ
    have hd : dist (ρ, c, q') (a, a, q) < δ := by
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, dist_eq_norm]
      exact max_lt hρa (max_lt hc hq)
    have := hball (ρ, c, q') hd
    rw [dist_eq_norm] at this
    simpa [hφ.self] using this.le
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_uIcc c r)
    left_mem_uIcc right_mem_uIcc
  rw [hφ.self, Real.norm_eq_abs] at this
  have e : φ r c q' - r • vlasovField (selfField ω f) a q - (q' - c • vlasovField (selfField ω f) a q) =
      φ r c q' - q' - (r - c) • vlasovField (selfField ω f) a q := by
    rw [sub_smul]; abel
  rw [e] at this
  exact this

/-- **Chain rule along a moving characteristic.** If `Y` has derivative `Y'` at `s₀` and
`φ_{a,b}` (with `a = t + s₀ + σ`, `b = t + s₀`) has derivative `D` at `Y s₀`, then
`s ↦ φ_{t+s+σ, t+s}(Y s)` has derivative `V(a, φ_{a,b}(Y s₀)) + D (Y' - V(b, Y s₀))` at `s₀`.
Route: `φ_{a+h, b+h}(Y_{s₀+h}) = φ_{a+h, a}(φ_{a,b}(φ_{b, b+h}(Y_{s₀+h})))` (group law), and the
inner and outer factors are expanded by `time_taylor`. -/
theorem IsVlasovCharacteristic.hasDerivAt_path (hf : IsClassicalVPSolution ω f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : IsVlasovCharacteristic ω f φ) {Y : ℝ → Phase}
    {Y' : Phase} {s₀ t σ : ℝ} (hY : HasDerivAt Y Y' s₀) {D : Phase →L[ℝ] Phase}
    (hD : HasFDerivAt (φ (t + s₀ + σ) (t + s₀)) D (Y s₀)) :
    HasDerivAt (fun s => φ (t + s + σ) (t + s) (Y s))
      (vlasovField (selfField ω f) (t + s₀ + σ) (φ (t + s₀ + σ) (t + s₀) (Y s₀)) +
        D (Y' - vlasovField (selfField ω f) (t + s₀) (Y s₀))) s₀ := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = t + s₀ + σ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = t + s₀ := ⟨_, rfl⟩
  rw [← ha, ← hb] at hD ⊢
  obtain ⟨V, hV⟩ : ∃ V : ℝ → Phase → Phase, V = vlasovField (selfField ω f) := ⟨_, rfl⟩
  rw [← hV]
  have hYc : Tendsto (fun h => Y (s₀ + h)) (𝓝 0) (𝓝 (Y s₀)) := by
    have := hY.continuousAt.tendsto
    have h2 : Tendsto (fun h : ℝ => s₀ + h) (𝓝 0) (𝓝 s₀) := by
      simpa using (tendsto_const_nhds (x := s₀)).add (tendsto_id (x := (𝓝 (0 : ℝ))))
    exact this.comp h2
  -- step 1: `u h = φ_{b, b+h}(Y_{s₀+h})`
  have h1 : HasDerivAt (fun h => φ b (b + h) (Y (s₀ + h))) (Y' - V b (Y s₀)) 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ, hδ, hT⟩ := hφ.time_taylor hf b (Y s₀) (half_pos hε)
    have hYo := (Asymptotics.isLittleO_iff.1 (hasDerivAt_iff_isLittleO_nhds_zero.1 hY))
      (half_pos hε)
    filter_upwards [hYo, hYc (Metric.ball_mem_nhds (Y s₀) hδ),
      Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh1 hh2 hh3
    rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hh2
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh3
    have e1 := hT b (b + h) (Y (s₀ + h)) (by simpa using hδ) (by simpa using hh3) hh2
    simp only [zero_add, add_zero, hφ.self, Real.norm_eq_abs] at hh1 ⊢
    have e2 : φ b (b + h) (Y (s₀ + h)) - Y s₀ - h • (Y' - V b (Y s₀)) =
        (φ b (b + h) (Y (s₀ + h)) - Y (s₀ + h) - (b - (b + h)) • V b (Y s₀)) +
          (Y (s₀ + h) - Y s₀ - h • Y') := by
      rw [smul_sub, show b - (b + h) = -h by ring, neg_smul]; abel
    rw [e2, hV]
    rw [← hV]
    have e3 : |b - (b + h)| = |h| := by rw [show b - (b + h) = -h by ring, abs_neg]
    rw [e3] at e1
    calc _ ≤ ‖φ b (b + h) (Y (s₀ + h)) - Y (s₀ + h) - (b - (b + h)) • V b (Y s₀)‖ +
          ‖Y (s₀ + h) - Y s₀ - h • Y'‖ := norm_add_le _ _
      _ ≤ ε / 2 * |h| + ε / 2 * |h| := add_le_add (by rw [hV]; exact e1) hh1
      _ = ε * |h| := by ring
  -- step 2: `v h = φ_{a,b}(u h)`
  have hu0 : φ b (b + 0) (Y (s₀ + 0)) = Y s₀ := by simp [hφ.self]
  have h2 : HasDerivAt (fun h => φ a b (φ b (b + h) (Y (s₀ + h)))) (D (Y' - V b (Y s₀))) 0 := by
    rw [← hu0] at hD
    exact hD.comp_hasDerivAt 0 h1
  -- step 3: `w h = φ_{a+h, a}(v h)`
  have hv0 : φ a b (φ b (b + 0) (Y (s₀ + 0))) = φ a b (Y s₀) := by rw [hu0]
  have h3 : HasDerivAt (fun h => φ (a + h) a (φ a b (φ b (b + h) (Y (s₀ + h)))))
      (V a (φ a b (Y s₀)) + D (Y' - V b (Y s₀))) 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ, hδ, hT⟩ := hφ.time_taylor hf a (φ a b (Y s₀)) (half_pos hε)
    have hvc : Tendsto (fun h => φ a b (φ b (b + h) (Y (s₀ + h)))) (𝓝 0)
        (𝓝 (φ a b (Y s₀))) := by
      have := h2.continuousAt.tendsto; rwa [hv0] at this
    have hvo := (Asymptotics.isLittleO_iff.1 (hasDerivAt_iff_isLittleO_nhds_zero.1 h2))
      (half_pos hε)
    filter_upwards [hvo, hvc (Metric.ball_mem_nhds _ hδ),
      Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh1 hh2 hh3
    rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hh2
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh3
    have e1 := hT (a + h) a (φ a b (φ b (b + h) (Y (s₀ + h)))) (by simpa using hh3)
      (by simpa using hδ) hh2
    simp only [zero_add, add_zero, hφ.self, Real.norm_eq_abs] at hh1 ⊢
    rw [show a + h - a = h by ring] at e1
    have e2 : φ (a + h) a (φ a b (φ b (b + h) (Y (s₀ + h)))) - φ a b (Y s₀) -
        h • (V a (φ a b (Y s₀)) + D (Y' - V b (Y s₀))) =
        (φ (a + h) a (φ a b (φ b (b + h) (Y (s₀ + h)))) - φ a b (φ b (b + h) (Y (s₀ + h))) -
          h • V a (φ a b (Y s₀))) +
          (φ a b (φ b (b + h) (Y (s₀ + h))) - φ a b (Y s₀) - h • D (Y' - V b (Y s₀))) := by
      rw [smul_add]; abel
    rw [e2]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ ε / 2 * |h| + ε / 2 * |h| := add_le_add (by rw [hV]; exact e1) hh1
      _ = ε * |h| := by ring
  -- step 4: the group law
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at h3 ⊢
  have e : ∀ h : ℝ, φ (t + (s₀ + h) + σ) (t + (s₀ + h)) (Y (s₀ + h)) =
      φ (a + h) a (φ a b (φ b (b + h) (Y (s₀ + h)))) := by
    intro h
    rw [hφ.comp_aux hf, hφ.comp_aux hf, ha, hb]; ring_nf
  simp only [e] at h3 ⊢
  simp only [zero_add, add_zero, hφ.self] at h3
  rw [← ha, ← hb]
  exact h3

end Char

end CoulombCutoff

module

public import RieszChaos.ProofsB.Cut.MarkAddPrimitive
public import RieszChaos.ProofsB.Cut.SymbolCenter
public import RieszChaos.ProofsB.MicShellP

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter

/-- The separately centred general-symbol source has zero mean in each
mark under the sampling density. -/
theorem cut_mark_shell_center {α : ℝ} {χ : ℝ → ℝ} {r : ℝ}
    {f : ℝ → Phase → ℝ} {a : ℝ → Phase → Pos} (t : ℝ)
    [IsProbabilityMeasure (vlasovMeasure f t)]
    (hQ : Measurable (Function.uncurry (mthree_raw_symbol_shell α χ r (a t))))
    (hrow : ∀ z, Integrable (mthree_raw_symbol_shell α χ r (a t) z) (vlasovMeasure f t))
    (hI : Integrable (Function.uncurry (mthree_raw_symbol_shell α χ r (a t)))
      ((vlasovMeasure f t).prod (vlasovMeasure f t))) :
    IsSeparatelyCentred (vlasovMeasure f t) (cut_mark_shell α χ r f a t) :=
  (cut_symbol_center (mthree_raw_symbol_shell_comm α χ r (a t)) hQ hrow hI).2.2

/-- Separate centring and the launch-time law are checked without
requiring that the sampling law generate the characteristic field. -/
theorem cut_mark_primitive_center {T h s : ℝ} (hT : 0 < T) (hh : 0 < h)
    {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {q : ℝ → Phase → Phase → ℝ}
    (hs : s ∈ profileTimeInterval T)
    (hpres : ∀ t ∈ profileTimeInterval T, MeasurePreserving (Φ t s)
      (vlasovMeasure f s) (vlasovMeasure f t))
    (hcent : ∀ t ∈ profileTimeInterval T, IsSeparatelyCentred (vlasovMeasure f t) (q t))
    (hm : ∀ t ∈ profileTimeInterval T, Measurable (Function.uncurry (q t)))
    (hsym : ∀ t ∈ profileTimeInterval T, ∀ z w, q t z w = q t w z)
    (hfub : ∀ z : Phase, Integrable
      (fun p : Phase × ℝ => (1-p.2/h)*
        q (micClamp T (s+p.2)) (Φ (micClamp T (s+p.2)) s z) (Φ (micClamp T (s+p.2)) s p.1))
      ((vlasovMeasure f s).prod (volume.restrict (Ioc 0 h)))) :
    IsSeparatelyCentred (vlasovMeasure f s) (micTriKernel T h q Φ s) := by
  let μ := vlasovMeasure f s
  have hrow (z : Phase) : ∫ w, micTriKernel T h q Φ s z w ∂μ = 0 := by
    have hzero (u : ℝ) : ∫ w, (1-u/h)*q (micClamp T (s+u))
        (Φ (micClamp T (s+u)) s z) (Φ (micClamp T (s+u)) s w) ∂μ = 0 := by
      let t := micClamp T (s+u)
      have ht : t ∈ profileTimeInterval T := micClamp_mem hT _
      let G (w : Phase) := q t (Φ t s z) w
      have hG : Measurable G := (hm t ht).comp (measurable_const.prodMk measurable_id)
      have hmap : (∫ w, G (Φ t s w) ∂μ) = ∫ w, G w ∂vlasovMeasure f t := by
        rw [← (hpres t ht).map_eq]
        exact (integral_map (hpres t ht).measurable.aemeasurable hG.aestronglyMeasurable).symm
      change (∫ w, (1-u/h)*G (Φ t s w) ∂μ) = 0
      rw [integral_const_mul,hmap]
      have hz : (∫ w, G w ∂vlasovMeasure f t) = 0 := (hcent t ht).1 (Φ t s z)
      rw [hz,mul_zero]
    simp only [micTriKernel,intervalIntegral.integral_of_le hh.le]
    rw [integral_integral_swap (hfub z)]
    simp only [hzero,integral_zero]
  refine ⟨hrow,?_⟩
  intro w
  have hs' (z : Phase) : micTriKernel T h q Φ s z w = micTriKernel T h q Φ s w z := by
    unfold micTriKernel
    congr 1
    funext u
    rw [hsym _ (micClamp_mem hT _)]
  simpa only [hs'] using hrow w

/-- The exact tangent derivative of the centred symbol primitive is its
averaged source minus its instantaneous source. -/
theorem cut_mark_symbol_tangent {α T h r : ℝ} {χ : ℝ → ℝ}
    {f g : ℝ → Phase → ℝ} {a : ℝ → Phase → Pos} {Φ : ℝ → ℝ → Phase → Phase}
    (hT : 0 < T) (hh : 0 < h) (hframe : IsVlasovFrame α T g Φ)
    (hβ : ContinuousOn (fun w : ℝ × Phase × Phase => cut_mark_shell α χ r f a w.1 w.2.1 w.2.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (z w : Phase) :
    HasDerivWithinAt
      (fun t => micTriKernel T h (cut_mark_shell α χ r f a) Φ t (Φ t s z) (Φ t s w))
      (micTriDrift T h (cut_mark_shell α χ r f a) Φ s z w) (profileTimeInterval T) s :=
  mic_tri_hasDerivWithinAt hT hframe hh hβ hs z w

/-- The symbol transport identity uses the generating frame g in the
force discrepancy and the sampling density f in the centred shell. -/
theorem cut_mark_symbol_transport {α T h r : ℝ} {χ : ℝ → ℝ}
    {f g : ℝ → Phase → ℝ} {a : ℝ → Phase → Pos} {Φ : ℝ → ℝ → Phase → Phase}
    (hT : 0 < T) (hh : 0 < h) (hframe : IsVlasovFrame α T g Φ)
    {N : ℕ} {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S)
    (hβ : ContinuousOn (fun w : ℝ × Phase × Phase => cut_mark_shell α χ r f a w.1 w.2.1 w.2.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase)))) :
    let P := micTriKernel T h (cut_mark_shell α χ r f a) Φ
    (∀ t ∈ profileTimeInterval T, ∀ w : Phase × Phase,
      DifferentiableAt ℝ (fun p : Phase × Phase => P t p.1 p.2) w) →
    ContinuousOn (fun w : ℝ × Phase × Phase =>
      fderiv ℝ (fun p : Phase × Phase => P w.1 p.1 p.2) w.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) →
    TransportDifferentiable T S (fun t Z => pairKernelAverage (P t) Z) ∧
    ∀ {s : ℝ}, s ∈ profileTimeInterval T → ∀ {Z : Config N}, IsCollisionFree Z →
      particleTransportDerivative T S (fun t Z => pairKernelAverage (P t) Z) s Z =
        pairKernelAverage (micTriDrift T h (cut_mark_shell α χ r f a) Φ s) Z +
          (N:ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
            (if i < j then micForcePair α g P s Z i j else 0) := by
  intro P hP hPd
  exact mic_lagWeak_transport hT hframe hS P
    (micTriDrift T h (cut_mark_shell α χ r f a) Φ) hP hPd
    (fun s hs z w => cut_mark_symbol_tangent hT hh hframe hβ hs z w)

end RieszChaos.ProofsB

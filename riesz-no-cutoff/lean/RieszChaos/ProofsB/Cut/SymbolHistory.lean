module

public import RieszChaos.ProofsB.M3.History
public import RieszChaos.Infra.Asymptotics

@[expose] public section
namespace RieszChaos.ProofsB
open Set

variable {ι : Type*} {N : ℕ}

/-- Evaluate a local formula on any extension of the two observed histories. -/
noncomputable def cut_history (L : ℝ)
    (data : ι → ℝ → (Phase → ℝ) × (Phase → Pos))
    (P : ι → ConfigObservable N) : SymbolCorrectionFamily N :=
  fun f a => mthree_history L data P (fun t => (f t,a t))

/-- Sharp locality, including the derivative at the upper endpoint. There
are no assumptions on the comparison density or symbol. -/
theorem cut_history_local {T L : ℝ}
    (hL : L < (N : ℝ) ^ (-2 * coulombOmega))
    (data : ι → ℝ → (Phase → ℝ) × (Phase → Pos)) (P : ι → ConfigObservable N)
    (S : ℝ → Config N → Config N)
    {f f' : ℝ → Phase → ℝ} {a a' : ℝ → Phase → Pos} {s : ℝ} (hs : s ∈ Icc 0 T)
    (hf : ∀ t ∈ Icc 0 (s + (N : ℝ) ^ (-2 * coulombOmega)), f t = f' t)
    (ha : ∀ t ∈ Icc 0 (s + (N : ℝ) ^ (-2 * coulombOmega)), a t = a' t)
    (r : ℝ) (hr : r ∈ Icc 0 s) :
    cut_history L data P f a r = cut_history L data P f' a' r ∧
    ∀ Z : Config N, particleTransportDerivative T S (cut_history L data P f a) r Z +
        pairKernelAverage (separatelyCentredKernel (vlasovMeasure f r) (symbolKernel 2 a r)) Z =
      particleTransportDerivative T S (cut_history L data P f' a') r Z +
        pairKernelAverage (separatelyCentredKernel (vlasovMeasure f' r) (symbolKernel 2 a' r)) Z := by
  have hr' : r ∈ profileTimeInterval T := ⟨hr.1, by linarith [hr.2, hs.2]⟩
  have he : EqOn (fun t => (f t,a t)) (fun t => (f' t,a' t))
      (Icc 0 (s + (N : ℝ) ^ (-2 * coulombOmega))) :=
    fun t ht => Prod.ext (hf t ht) (ha t ht)
  have h := mthree_history_transport (data := data) (P := P) hL hr.2 hr' he S
  have ht : r ∈ Icc 0 (s + (N : ℝ) ^ (-2 * coulombOmega)) :=
    ⟨hr.1, hr.2.trans (le_add_of_nonneg_right (by positivity))⟩
  refine ⟨(h 0).1, fun Z => congrArg₂ (· + ·) (h Z).2 ?_⟩
  unfold vlasovMeasure symbolKernel
  rw [hf r ht, ha r ht]

end RieszChaos.ProofsB

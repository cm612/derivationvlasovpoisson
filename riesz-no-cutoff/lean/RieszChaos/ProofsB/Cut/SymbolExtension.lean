module

public import RieszChaos.ProofsB.Cut.SymbolAssemble

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory
open scoped Topology

/-- The family in the symbol conclusion is chosen after fixing the reference
pair. Complete an observed prefix with the reference data. -/
noncomputable def cut_symbol_complete {X : Type*} (f g : ℝ → X) (u : ℝ) (t : ℝ) : X :=
  if t ∈ Icc 0 u then g t else f t

theorem cut_symbol_complete_self {X : Type*} (f : ℝ → X) (u : ℝ) :
    cut_symbol_complete f f u = f := by
  funext t
  simp [cut_symbol_complete]

theorem cut_symbol_complete_eq {X : Type*} {f g : ℝ → X} {u v : ℝ} (hu : u ≤ v)
    (h : ∀ t ∈ Icc 0 v, f t = g t) : cut_symbol_complete f g u = f := by
  funext t
  unfold cut_symbol_complete
  split
  · rename_i ht
    exact (h t ⟨ht.1,ht.2.trans hu⟩).symm
  · rfl

/-- Select the correction for the completed input. No hypotheses are
imposed on the comparison input past the observed interval. -/
noncomputable def cut_symbol_selector (T : ℝ) (S : (N : ℕ) → ℝ → Config N → Config N)
    (f : ℝ → Phase → ℝ) (a : ℝ → Phase → Pos) : (N : ℕ) → ConfigObservable N := by
  classical
  exact if h : cut_symbol_at T f a S then Classical.choose h else fun _ _ _ => 0

noncomputable def cut_symbol_extension (T : ℝ) (S : (N : ℕ) → ℝ → Config N → Config N)
    (f : ℝ → Phase → ℝ) (a : ℝ → Phase → Pos) (N : ℕ) : SymbolCorrectionFamily N :=
  fun g b r =>
    if N = 0 then cut_symbol_selector T S f a N r
    else
      let u := r + (N:ℝ)^(-2*coulombOmega)/2
      cut_symbol_selector T S (cut_symbol_complete f g u) (cut_symbol_complete a b u) N r

theorem cut_symbol_extension_self (T : ℝ) (S : (N : ℕ) → ℝ → Config N → Config N)
    (f : ℝ → Phase → ℝ) (a : ℝ → Phase → Pos) (N : ℕ) :
    cut_symbol_extension T S f a N f a = cut_symbol_selector T S f a N := by
  funext r
  simp [cut_symbol_extension,cut_symbol_complete_self]

/-- Leave a strict margin for the derivative from the right at the
comparison endpoint. Particle number zero has no positive lookahead. -/
theorem cut_symbol_extension_local {T : ℝ} (S : (N : ℕ) → ℝ → Config N → Config N)
    {f g : ℝ → Phase → ℝ} {a b : ℝ → Phase → Pos} (N : ℕ)
    {s : ℝ} (hs : s ∈ Icc 0 T)
    (hf : ∀ t ∈ Icc 0 (s + (N : ℝ)^(-2*coulombOmega)), f t = g t)
    (ha : ∀ t ∈ Icc 0 (s + (N : ℝ)^(-2*coulombOmega)), a t = b t)
    (r : ℝ) (hr : r ∈ Icc 0 s) :
    let P := cut_symbol_extension T S f a N
    P f a r = P g b r ∧ ∀ Z : Config N,
      particleTransportDerivative T (S N) (P f a) r Z +
        pairKernelAverage (separatelyCentredKernel (vlasovMeasure f r) (symbolKernel 2 a r)) Z =
      particleTransportDerivative T (S N) (P g b) r Z +
        pairKernelAverage (separatelyCentredKernel (vlasovMeasure g r) (symbolKernel 2 b r)) Z := by
  intro P
  let H := (N:ℝ)^(-2*coulombOmega)
  have ht : r ∈ Icc 0 (s + H) := ⟨hr.1,hr.2.trans (le_add_of_nonneg_right (by unfold H; positivity))⟩
  have htime : r ∈ profileTimeInterval T := ⟨hr.1,by linarith [hr.2,hs.2]⟩
  have he : P f a =ᶠ[𝓝 r] P g b := by
    by_cases hn : N = 0
    · exact Eventually.of_forall fun t => by simp [P,cut_symbol_extension,hn]
    have hp : 0 < H := by unfold H; positivity
    filter_upwards [gt_mem_nhds (show r < s + H/2 by linarith [hr.2])] with t ht'
    have hu : t + H/2 ≤ s + H := by linarith
    rw [show P f a = _ from cut_symbol_extension_self T S f a N]
    simp only [P,cut_symbol_extension,ite_eq_right hn]
    rw [cut_symbol_complete_eq hu hf,cut_symbol_complete_eq hu ha]
  refine ⟨he.eq_of_nhds,fun Z => congrArg₂ (· + ·) ?_ ?_⟩
  · unfold particleTransportDerivative
    apply Filter.EventuallyEq.derivWithin_eq_of_mem _ htime
    filter_upwards [he.filter_mono nhdsWithin_le_nhds] with t h
    exact congrFun h _
  · unfold vlasovMeasure symbolKernel
    rw [hf r ht,ha r ht]

end RieszChaos.ProofsB

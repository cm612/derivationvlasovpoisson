module

public import RieszChaos.ProofsB.Cut.SubIndependentInput

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter
open scoped Topology

noncomputable def cut_outer_kernel (D : CutTrial) (N : ℕ) (a b s : ℝ) (z w : Phase) :=
  cut_sub_regular_kernel D N a s z w - cut_sub_regular_kernel D N b s z w

/-- A correction for the full difference of the endpoint kernels. -/
def cut_outer_step (D : CutTrial) (N : ℕ) (a b E : ℝ) : Prop :=
  ∃ P : ConfigObservable N, SmoothSymmetricCorrection D.T (D.S N) P ∧ ∀ s ∈ Icc 0 D.T,
    MicroIntegrable D.T (D.F N) (D.S N) P (cut_outer_kernel D N a b) s ∧
    cut_sub_stage_error D N P (cut_outer_kernel D N a b) s ≤ E

theorem cut_outer_mono {D : CutTrial} {N : ℕ} {a b E E' : ℝ}
    (h : cut_outer_step D N a b E) (he : E ≤ E') : cut_outer_step D N a b E' := by
  obtain ⟨P,hP,H⟩ := h
  exact ⟨P,hP,fun s hs => ⟨(H s hs).1,(H s hs).2.trans he⟩⟩

noncomputable def cut_outer_power : ℝ := 1/10000

def cut_outer_dyadic_at (D : CutTrial) : Prop :=
  ∃ R₀ > 0, ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ r : ℝ, (N:ℝ)^(-((17:ℝ)/100)) ≤ r →
    r ≤ R₀ → cut_outer_step D N (r/2) r (C * r^cut_outer_power)

/-- Only the final annulus may have a non-dyadic ratio. -/
def cut_outer_last_at (D : CutTrial) : Prop :=
  ∃ B : ℝ → ℝ, Tendsto B (nhdsWithin 0 (Ioi 0)) (𝓝 0) ∧
    ∀ᶠ R : ℝ in nhdsWithin 0 (Ioi 0), ∀ᶠ N : ℕ in atTop,
      ∀ a : ℝ, a ≤ R → R < 2*a → cut_outer_step D N a R (B R)

end RieszChaos.ProofsB

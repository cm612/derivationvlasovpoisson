module

public import RieszChaos.ProofsB.VarSup.ProcessData

/-! # Comparing a stopped path with a compact family by a finite grid (TeX 605–647) -/

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {T : ℝ} {E : Type} [MetricSpace E] {d : ℕ}

/-- An open set of vectors on a grid. Its centre ranges over the sampled paths. -/
def varSupGridTube (K : Set C(Icc (0 : ℝ) T, E)) (g : Fin d → Icc (0 : ℝ) T)
    (ε : ℝ) : Set (Fin d → E) :=
  {v | ∃ y ∈ K, ∀ i, dist (v i) (y (g i)) < 2 * ε}

theorem varSup_grid_tube_open (K : Set C(Icc (0 : ℝ) T, E)) (g : Fin d → Icc (0 : ℝ) T)
    (ε : ℝ) : IsOpen (varSupGridTube K g ε) := by
  rw [show varSupGridTube K g ε =
      ⋃ y ∈ K, ⋂ i, {v : Fin d → E | dist (v i) (y (g i)) < 2 * ε} by
        ext; simp [varSupGridTube]]
  exact isOpen_biUnion fun y _ => isOpen_iInter_of_finite fun i =>
    isOpen_lt ((continuous_apply i).dist continuous_const) continuous_const

/-- On the prefix, use the grid point immediately to the left. Thus no
estimate at a time after a possible hit enters the comparison. -/
theorem varSup_grid_tube_compare {K : Set C(Icc (0 : ℝ) T, E)}
    {g : Fin d → Icc (0 : ℝ) T} {ε r : ℝ}
    (hg : ∀ t, ∃ i, g i ≤ t ∧ dist (g i) t < r)
    (hk : ∀ y ∈ K, ∀ s t, dist s t < r → dist (y s) (y t) < ε)
    {l : E → ℝ} {M : ℝ} {x : C(Icc (0 : ℝ) T, E)} {v : Fin d → E}
    (hv : v ∈ varSupGridTube K g ε)
    (hx : ∀ s t, s ≤ t → VarSupPrefix l M x t → dist s t < r → dist (x s) (x t) ≤ ε)
    (ha : ∀ i, VarSupPrefix l M x (g i) → dist (v i) (x (g i)) ≤ ε) :
    ∃ y ∈ K, ∀ t, VarSupPrefix l M x t → dist (x t) (y t) ≤ 5 * ε := by
  obtain ⟨y,hy,hv⟩ := hv
  refine ⟨y,hy,?_⟩
  intro t ht
  obtain ⟨i,hit,hd⟩ := hg t
  have h₁ := hx _ t hit ht hd
  have h₂ := ha i (varSup_prefix_mono ht hit)
  have h₃ := hv i
  have h₄ := hk y hy _ t hd
  rw [dist_comm] at h₁ h₂
  linarith [dist_triangle (x t) (x (g i)) (y t),
    dist_triangle (x (g i)) (v i) (y t), dist_triangle (v i) (y (g i)) (y t)]

end RieszChaos.ProofsB

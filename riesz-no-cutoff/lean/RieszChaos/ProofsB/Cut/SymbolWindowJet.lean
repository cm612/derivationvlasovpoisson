module

public import RieszChaos.ProofsB.Cut.SymbolWindow
public import RieszChaos.ProofsB.Cut.MarkAddPrimitive

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set

/-- The one-particle projection in the doubly centred triangular primitive.
The same constant works for all truncation radii, scales and window lengths. -/
def cut_symbol_window_jets (α T : ℝ) (χ : ℝ → ℝ) (f : ℝ → Phase → ℝ)
    (a : ℝ → Phase → Pos) (Φ : ℝ → ℝ → Phase → Phase) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 1 ≤ R → ∀ r : ℝ, 0 < r → ∀ h : ℝ, 0 < h → h ≤ 1 →
    ∀ s ∈ Icc 0 T, ∀ x : Pos,
    let t := fun u => micClamp T (s+u)
    let E := cut_mark_shell_projection α χ r f (mthree_truncated_symbol χ R a)
    let F := fun u v => E (t u) (Φ (t u) s (x,v))
    let e := fun v => ∫ u in (0:ℝ)..h, (1-u/h)*F u v
    let d := fun v => h⁻¹ * (∫ u in (0:ℝ)..h, F u v) - F 0 v
    ContDiff ℝ 3 e ∧ ContDiff ℝ 3 d ∧ ∀ v, ∀ k, 1 ≤ k → k ≤ 3 →
      ‖iteratedFDeriv ℝ k e v‖ ≤ K*r^(3-α)*h^2 ∧
      ‖iteratedFDeriv ℝ k d v‖ ≤ 2*(K*r^(3-α))*h

set_option maxHeartbeats 500000 in
theorem cut_symbol_window_of_position {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile α T f)
    {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds T a)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovFrame α T f Φ)
    (hc : ∀ s ∈ Icc (0:ℝ) T, ∀ u ∈ Icc (0:ℝ) 1, ContDiff ℝ 4 (Φ (s+u) s))
    {C : ℝ} (hC : 0 ≤ C)
    (HX : ∀ s ∈ Icc (0:ℝ) T, ∀ u ∈ Icc (0:ℝ) 1, ∀ k, 1 ≤ k → k ≤ 3 → ∀ x v,
      ‖iteratedFDeriv ℝ k (fun w => (Φ (s+u) s (x,w)).1) v‖ ≤ C*u) :
    cut_symbol_window_jets α T χ f a Φ := by
  obtain ⟨B,hB,H⟩ := cut_symbol_field_uniform hf ha hχ 3
  let A := (Nat.factorial 3 : ℝ)*(max 1 C)^3
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨A*B,by positivity,?_⟩
  intro R hR r hr h hh hh1 s hs x t E F e d
  let G := fun u => cut_symbol_marginal_field α χ r f (mthree_truncated_symbol χ R a) (t u)
  let X := fun u (v : Pos) => (Φ (t u) s (x,v)).1
  have ht (u : ℝ) (hu : u ∈ Icc 0 h) : t u = s+u :=
    micClamp_of_mem ⟨add_nonneg hs.1 hu.1,add_le_add hs.2 (hu.2.trans hh1)⟩
  have hX (u : ℝ) (hu : u ∈ Icc 0 h) : ContDiff ℝ (3:ℕ) (X u) := by
    unfold X
    rw [ht u hu]
    exact (((hc s hs u ⟨hu.1,hu.2.trans hh1⟩).of_le (by norm_num : (↑(3:ℕ) : WithTop ℕ∞) ≤ 4)).comp
      (contDiff_const.prodMk contDiff_id)).fst
  have hx (u : ℝ) (hu : u ∈ Icc 0 h) (v : Pos) (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 3) :
      ‖iteratedFDeriv ℝ k (X u) v‖ ≤ C*h := by
    unfold X
    rw [ht u hu]
    exact (HX s hs u ⟨hu.1,hu.2.trans hh1⟩ k hk hk' x v).trans (mul_le_mul_of_nonneg_left hu.2 hC)
  have HG (u : ℝ) := H R hR r hr (t u) (micClamp_mem hf.hT _)
  have hj := cut_symbol_time_jet (n := 3) (X := X) (G := G) hh hh1
    (by positivity : 0 ≤ B*r^(3-α)) hX (fun u _ => (HG u).1) hx
    (fun u _ y j hj => (HG u).2 j hj y)
    (cut_symbol_observable_continuous hf hΦ ha hχ hR hr hs x).measurable
  rw [mul_assoc A B]
  exact hj

end RieszChaos.ProofsB

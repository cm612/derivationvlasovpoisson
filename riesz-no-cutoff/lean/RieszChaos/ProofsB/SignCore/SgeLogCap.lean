module

public import RieszChaos.ProofsB.SignCore.SgeLogRange
public import RieszChaos.ProofsB.SignCore.SgeFactorChain

/-! # Uniform high-order majorants for the log determinant of a diagonal block -/
@[expose] public section
namespace RieszChaos.ProofsB
open Set
open scoped ContDiff

variable {ι κ P : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {U : P → Set (ι × κ → ℝ)}

theorem sge_unit_weight (ho : ∀ p, IsOpen (U p)) :
    SgqWeight U (fun _ _ _ => 1) := by
  refine ⟨ho,fun _ _ _ => zero_le_one,fun _ _ _ _ => rfl,⟨1,zero_le_one,?_⟩,
    ⟨1,zero_le_one,?_⟩⟩ <;> intros <;> simp

theorem sge_log_jet_cap (ho : ∀ p, IsOpen (U p)) (e : ι)
    {F : P → (ι × κ → ℝ) → κ × κ → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (J : ℕ)
    (hf : ∀ p i, ContDiffOn ℝ ∞ (fun x => F p x i) (U p))
    (hd : ∀ p, ∀ x ∈ U p, |sgeDetFn (F p x) - 1| ≤ 1/2)
    (hb : ∀ m ≤ J, ∀ a : Fin m → ι × κ, ∀ p, ∀ x ∈ U p, ∀ i,
      |iteratedFDeriv ℝ m (fun y => F p y i) x (fun j => Pi.single (a j) 1)| ≤ B) :
    (∀ p, ContDiffOn ℝ ∞ (sgeLogFn ∘ F p) (U p)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, 0 < n → n ≤ J → ∀ a : Fin n → ι × κ,
      ∀ p, ∀ x ∈ U p,
        |iteratedFDeriv ℝ n (sgeLogFn ∘ F p) x (fun i => Pi.single (a i) 1)| ≤ C := by
  have hs (p : P) : ContDiffOn ℝ ∞ (F p) (U p) := contDiffOn_pi.mpr (hf p)
  have hs' (p : P) (x) (hx : x ∈ U p) := (hs p).contDiffAt ((ho p).mem_nhds hx)
  refine ⟨fun p x hx =>
    ((sge_log_fn_at (hd p x hx)).comp x (hs' p x hx)).contDiffWithinAt, ?_⟩
  have hinner (m : ℕ) (hm : m ≤ J) (a : Fin m → ι × κ) (p : P) (x) (hx : x ∈ U p) :
      ‖iteratedFDeriv ℝ m (F p) x (fun i => Pi.single (a i) 1)‖ ≤ B := by
    refine (pi_norm_le_iff_of_nonneg hB).mpr (fun i => ?_)
    let L : (κ × κ → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have h := hb m hm a p x hx i
    change |iteratedFDeriv ℝ m (L ∘ F p) x _| ≤ B at h
    rw [L.iteratedFDeriv_comp_left (hs' p x hx) (by simp)] at h
    rw [Real.norm_eq_abs]
    exact h
  obtain ⟨A,hA,ha⟩ := sge_log_fn_bound κ B J
  have hbound (p) (x) (hx : x ∈ U p) : ‖F p x‖ ≤ B := by
    simpa using hinner 0 (Nat.zero_le _) Fin.elim0 p x hx
  have hstep (n : ℕ) (hn : 0 < n) (hnJ : n ≤ J) :=
    sge_factor_comp_bound (sge_unit_weight ho) e hn hB
      (F := F) (G := fun _ => sgeLogFn) (β := fun _ => A) (fun _ => hA)
      (fun p x hx => (hs' p x hx).of_le (by simp))
      (fun p x hx => (sge_log_fn_at (hd p x hx)).of_le (by simp))
      (fun m _ hm a p x hx => by simpa using hinner m (hm.trans hnJ) a p x hx)
      (fun m _ hm p x hx => ha m (hm.trans hnJ) _ (hbound p x hx) (hd p x hx))
  choose! C hc hu using hstep
  refine ⟨∑ i ∈ Finset.range (J+1), |C i * A|, by positivity, ?_⟩
  intro n hn hnJ a p x hx
  have h := hu n hn hnJ a p x hx
  simp only [Real.norm_eq_abs, mul_one] at h
  exact h.trans ((le_abs_self _).trans (Finset.single_le_sum
    (fun i _ => abs_nonneg (C i * A)) (Finset.mem_range.mpr (by omega))))

#print axioms sge_unit_weight
#print axioms sge_log_jet_cap
end RieszChaos.ProofsB

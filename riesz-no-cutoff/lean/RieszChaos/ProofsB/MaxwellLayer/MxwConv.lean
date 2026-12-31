module

public import RieszChaos.ProofsB.MaxwellLayer.MxwDefs
public import RieszChaos.Infra.Asymptotics

/-! # Convergence in the initial layer -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

/-- A negative power of the particle number tends to zero. -/
theorem mxw_rpow_tendsto {a : ℝ} (ha : a < 0) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ a) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (neg_pos.2 ha)).comp tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using h

/-- Convergence up to the time `N^(-γ)` for every `γ > ω/3`, from the layer estimate. -/
theorem mxw_convergence (H : Target) {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ}
    (hf : MaxwellProfile β ρ₀ T f) (hin : SymbolInput T f)
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N, IsRieszParticleFlow 2 (S N)) {γ : ℝ}
    (hγ : coulombOmega / 3 < γ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ t ∈ Icc (0 : ℝ) (min T ((N : ℝ) ^ (-γ))),
      tvDistPaper (particleLaw (S N) (f 0) t) (productLaw f t N) ≤ ε := by
  intro ε hε
  have hω : 0 < coulombOmega := by unfold coulombOmega; norm_num
  have hγ0 : 0 < γ := by linarith
  obtain ⟨e, he, h1, h2, h3⟩ : ∃ e : ℝ, 0 < e ∧ e < coulombOmega ∧ e < γ / 2 ∧
      e < 3 * γ - coulombOmega := by
    refine ⟨min (min coulombOmega (γ / 2)) (3 * γ - coulombOmega) / 2, ?_, ?_, ?_, ?_⟩
    · have : 0 < min (min coulombOmega (γ / 2)) (3 * γ - coulombOmega) :=
        lt_min (lt_min hω (by linarith)) (by linarith)
      linarith
    all_goals
      have hm : 0 < min (min coulombOmega (γ / 2)) (3 * γ - coulombOmega) :=
        lt_min (lt_min hω (by linarith)) (by linarith)
      have m1 := min_le_left (min coulombOmega (γ / 2)) (3 * γ - coulombOmega)
      have m2 := min_le_right (min coulombOmega (γ / 2)) (3 * γ - coulombOmega)
      have m3 := min_le_left coulombOmega (γ / 2)
      have m4 := min_le_right coulombOmega (γ / 2)
      linarith
  obtain ⟨C, hC, hb⟩ := H hf hin e he
  have hlim : Tendsto (fun N : ℕ => C * ((N : ℝ) ^ (e - coulombOmega) + (N : ℝ) ^ (e - γ / 2) +
      (N : ℝ) ^ (e - 3 * γ + coulombOmega))) atTop (𝓝 0) := by
    have := (((mxw_rpow_tendsto (a := e - coulombOmega) (by linarith)).add
      (mxw_rpow_tendsto (a := e - γ / 2) (by linarith))).add
      (mxw_rpow_tendsto (a := e - 3 * γ + coulombOmega) (by linarith))).const_mul C
    simpa using this
  filter_upwards [hlim.eventually (gt_mem_nhds hε), eventually_ge_atTop 1] with N hN hN1 t ht
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have ht0 := ht.1
  have htγ : t ≤ (N : ℝ) ^ (-γ) := ht.2.trans (min_le_right _ _)
  refine (hb N (S N) (hS N) t ⟨ht0, ht.2.trans (min_le_left _ _)⟩).trans (le_trans ?_ hN.le)
  have hsq : Real.sqrt t ≤ (N : ℝ) ^ (-(γ / 2)) := by
    refine (Real.sqrt_le_sqrt htγ).trans (le_of_eq ?_)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]
    congr 1; ring
  have hcu : t ^ 3 ≤ (N : ℝ) ^ (-(3 * γ)) := by
    refine (pow_le_pow_left₀ ht0 htγ 3).trans (le_of_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    congr 1; push_cast; ring
  have e1 : (N : ℝ) ^ (e - coulombOmega) = (N : ℝ) ^ e * (N : ℝ) ^ (-coulombOmega) := by
    rw [← Real.rpow_add hNpos]; congr 1
  have e2 : (N : ℝ) ^ (e - γ / 2) = (N : ℝ) ^ e * (N : ℝ) ^ (-(γ / 2)) := by
    rw [← Real.rpow_add hNpos]; congr 1
  have e3 : (N : ℝ) ^ (e - 3 * γ + coulombOmega) =
      (N : ℝ) ^ e * ((N : ℝ) ^ (-(3 * γ)) * (N : ℝ) ^ coulombOmega) := by
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1; ring
  rw [e1, e2, e3, ← mul_add, ← mul_add, ← mul_assoc]
  gcongr

end RieszChaos.ProofsB.Mxw

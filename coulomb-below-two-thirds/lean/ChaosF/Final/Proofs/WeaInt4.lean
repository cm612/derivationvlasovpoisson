module

public import ChaosF.Final.Proofs.WeaInt3
public import RepulsiveChaos.Infra.Flow.Reference
public import ChaosF.Gen.DensBasic

/-! # Job W3b, part 4: interval integrability of the centred pair sum `weaQ` along the flow (prefix `win_`)

Finite sums, the continuity of the self-field `E` along a continuous curve (copy of `trt_E_cont`, which is not
imported to keep the import chain of the Wea files), and the integrability of `u ↦ weaQ(u, Phi_u Z_0)`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set intervalIntegral
open scoped ENNReal ContDiff

/-- The self-field along a continuous curve in `[0,T]` is continuous (copy of `trt_E_cont`). -/
theorem win_E_cont {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C c f) (hT : 0 < T)
    {p : ℝ → Pos} (hp : ContinuousOn p (Icc 0 T)) :
    ContinuousOn (fun u => RepulsiveChaos.E f u (p u)) (Icc 0 T) := by
  have hk : ∀ t, max 0 (min t T) ∈ paddedWindow T pad := fun t => by
    refine ⟨lt_of_lt_of_le (by linarith [hf.pad_pos]) (le_max_left _ _), ?_⟩
    exact max_lt (by linarith [hf.pad_pos]) (lt_of_le_of_lt (min_le_right t T) (by linarith [hf.pad_pos]))
  have hkc : Continuous fun t : ℝ => max 0 (min t T) := by fun_prop
  have hE := dns_reference_clamped_field hf (fun t => max 0 (min t T)) hkc hk
  have h := hE.comp_continuousOn ((continuousOn_id).prodMk hp)
  refine h.congr ?_
  intro u hu
  have hu' : max 0 (min u T) = u := by
    rw [min_eq_left hu.2, max_eq_right hu.1]
  simp only [Function.comp, id]
  rw [hu']

/-- Interval integrability of a finite sum. -/
theorem win_sum_ii {a b : ℝ} {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (F i) volume a b) :
    IntervalIntegrable (fun u => ∑ i ∈ s, F i u) volume a b :=
  intervalIntegrable_iff.2 (integrable_finsetSum s fun i hi => intervalIntegrable_iff.1 (h i hi))

/-- The centred pair sum `weaQ` of the clamped data along a continuous curve is interval integrable. -/
theorem win_weaQ_ii {ζ : ℝ → ℝ} (hζ : Cutoff ζ) (β : ℝ) {T pad C c K : ℝ} {f φ : ℝ → Phase → ℝ}
    (hf : BaseData T pad C c f) (hφ : WeakTest T pad K φ) (hT : 0 < T) (hpad : 0 < pad) {N : ℕ} (hN : 2 ≤ N)
    {γ : ℝ → Config N} (hγc : Continuous γ) (t : ℝ) :
    IntervalIntegrable (fun u => weaQ ζ β (fun s => f (win_cl T s)) (fun s => φ (win_cl T s)) u (γ u)) volume 0 t := by
  have hε : 0 < coreRadius β N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hFq := win_f_cont hf hT hpad
  have hAk := win_vg_cont hφ hT hpad
  have hterm : ∀ i j : Fin N, IntervalIntegrable (fun u => if i < j then
      weaCentred (f (win_cl T u)) (weaPairKernel ζ β N (velocityGrad φ (win_cl T u))) (γ u i) (γ u j) else 0)
      volume 0 t := by
    intro i j
    by_cases hij : i < j
    · simp only [hij, ite_true]
      have h := win_Q_ii hζ hε hf.c_pos hf.C_pos.le hφ.K_pos.le hFq hAk
        (fun u w => wcb_rho_pt hf (win_cl_win hT hpad u) w)
        (fun u w => (hf.positive _ (win_cl_win hT hpad u) w).le)
        (fun u => ⟨(hf.probability _ (win_cl_win hT hpad u)).1, (hf.probability _ (win_cl_win hT hpad u)).2⟩)
        (fun q => wbt_vel_norm hφ (win_cl_win hT hpad q.1) q.2) hγc i j t
      unfold weaCentred weaPairKernel
      exact h
    · simp only [hij, ite_false]
      exact intervalIntegrable_const
  have hinner : ∀ i : Fin N, IntervalIntegrable (fun u => ∑ j : Fin N, if i < j then
      weaCentred (f (win_cl T u)) (weaPairKernel ζ β N (velocityGrad φ (win_cl T u))) (γ u i) (γ u j) else 0)
      volume 0 t := fun i => win_sum_ii Finset.univ (fun j _ => hterm i j)
  have houter := win_sum_ii Finset.univ (fun i _ => hinner i)
  unfold weaQ
  exact houter.const_mul _

end ChaosF

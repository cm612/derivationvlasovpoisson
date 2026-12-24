module

public import ChaosF.Section6.Proofs.RestoreAcceleration
public import ChaosF.Section6.Proofs.ProbeStabilityIntegrals

@[expose] public section
namespace ChaosF.S6

open Set MeasureTheory ChaosF.Proofs
set_option backward.isDefEq.respectTransparency false

/-- The position correction and the time-scaled velocity correction are
bounded by the sum of the coarse rows of the changed source labels. -/
theorem restore_corr_majorant {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N)
    (ξ ξ' : Fin N → Pos) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2)
    (hξ : ∀ l, ‖ξ l‖ ≤ 1) (hξ' : ∀ l, ‖ξ' l‖ ≤ 1) (i j : Fin N)
    (U : Finset (Fin N)) (hi : ξ i = ξ' i) (hU : ∀ k ∉ U, ξ k = ξ' k)
    (hR : 0 < scRf N) (hτ : 0 < scTau N) (t : ℝ) (ht : t ∈ Icc s F.θ) :
    let D := 1000 * max 0 (Bs 1) * scRf N * ∑ k ∈ U, F.Bw s Zh (Icc F.α F.θ) i k
    ‖(F.corr s (shift Zh ξ) i j t).1-(F.corr s (shift Zh ξ') i j t).1‖ ≤ D ∧
    scTau N*‖(F.corr s (shift Zh ξ) i j t).2-(F.corr s (shift Zh ξ') i j t).2‖ ≤ D := by
  dsimp only
  let Z := shift Zh ξ
  let Z' := shift Zh ξ'
  let K := 1000 * max 0 (Bs 1) * scRf N
  let c := K * charge N
  let b (k : Fin N) (u : ℝ) := ((scRf N + ‖(F.rel s Zh i k u).1‖)^3)⁻¹
  let m (u : ℝ) := c * ∑ k ∈ U,b k u
  let g (u : ℝ) := F.acc s Z i j u - F.acc s Z' i j u
  let D := K * ∑ k ∈ U, F.Bw s Zh (Icc F.α F.θ) i k
  have hb (k : Fin N) : IntegrableOn (b k) (Icc F.α F.θ) :=
    guard_B_int s Zh P Bs T pad Cf cf h i k hR
  have hm : IntegrableOn m (Icc F.α F.θ) :=
    (integrable_finsetSum U (fun k _ => hb k)).const_mul c
  have hm₀ (u : ℝ) : 0 ≤ m u := by unfold m c K charge b; positivity
  have hD : scTau N * (∫ u in Icc F.α F.θ,m u) = D := by
    unfold m D Pred.Bw
    rw [integral_const_mul,integral_finsetSum U (fun k _ => hb k),←Finset.mul_sum]
    unfold c
    ring
  have hsub : uIcc s t ⊆ Ioo (-pad/2) (F.E.T+pad/2) := by
    rw [uIcc_of_le ht.1]
    intro u hu
    exact ⟨by linarith [h.ok.start,h.mem.1,hu.1,h.env.data.pad_pos],
           by linarith [h.ok.stop,ht.2,hu.2,h.env.data.pad_pos]⟩
  have hA := (cap_acc_cont s Z P Bs T pad Cf cf h i j).mono hsub
  have hA' := (cap_acc_cont s Z' P Bs T pad Cf cf h i j).mono hsub
  have hw : ContinuousOn (fun u : ℝ => t-u) (uIcc s t) := (continuous_const.sub continuous_id).continuousOn
  have hp (u : ℝ) (hu : u ∈ Icc s t) : ‖g u‖ ≤ m u :=
    restore_acc_majorant s Zh ξ ξ' P Bs T pad Cf cf h hexp hξ hξ' i j U hi hU hR u
      ⟨h.mem.1.trans hu.1,hu.2.trans ht.2⟩
  change ‖(∫ u in s..t,(t-u) • F.acc s Z i j u) - (∫ u in s..t,(t-u) • F.acc s Z' i j u)‖ ≤ D ∧
    scTau N*‖(∫ u in s..t,F.acc s Z i j u) - (∫ u in s..t,F.acc s Z' i j u)‖ ≤ D
  constructor
  · have hIA : IntervalIntegrable (fun u => (t-u) • F.acc s Z i j u) volume s t := (hw.smul hA).intervalIntegrable
    have hIB : IntervalIntegrable (fun u => (t-u) • F.acc s Z' i j u) volume s t := (hw.smul hA').intervalIntegrable
    rw [←intervalIntegral.integral_sub hIA hIB]
    simp_rw [←smul_sub]
    have hh (u : ℝ) (hu : u ∈ Icc s t) : ‖(t-u) • g u‖ ≤ scTau N * m u := by
      rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hu.2)]
      exact mul_le_mul (by linarith [hu.1,ht.2,h.mem.1,h.ok.length] : t-u ≤ scTau N)
        (hp u hu) (norm_nonneg _) hτ.le
    have hbound := guard_integral_majorant F.α F.θ s t h.mem.1 ht.1 ht.2
      (fun u => (t-u) • g u) (fun u => scTau N*m u) (hm.const_mul _)
      (fun u => mul_nonneg hτ.le (hm₀ u)) hh
    rwa [integral_const_mul,hD] at hbound
  · rw [←intervalIntegral.integral_sub hA.intervalIntegrable hA'.intervalIntegrable]
    exact (mul_le_mul_of_nonneg_left
      (guard_integral_majorant F.α F.θ s t h.mem.1 ht.1 ht.2 g m hm hm₀ hp) hτ.le).trans_eq hD

end ChaosF.S6

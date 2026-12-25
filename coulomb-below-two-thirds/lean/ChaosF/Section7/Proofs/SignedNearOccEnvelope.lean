module

public import ChaosF.Section7.Proofs.SignedPhysicalOccupation
public import ChaosF.Section7.Proofs.SignedNearShells

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory ChaosF.Proofs S6
open scoped ENNReal

/-- The actual capped near impulse as a sum of physical-time
occupations. This form works with either a repeated visit edge or an
inverse-cube edge. -/
theorem signed_near_occ_envelope {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (hχ : RepulsiveChaos.RadialCutoff χ) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ)
    (ha : L.I.a ∈ paddedWindow F.E.T pad) (h1 : Icc L.I.a L.I.b ⊆ paddedWindow F.E.T pad)
    (he : 0 < F.E.ε N) (hh : 0 < L.I.h) (hd : 0 < rr L)
    (b : ℝ) (hb : 2*rr L ≤ b) (k : ℕ) (hk : b/rr L ≤ (2:ℝ)^k)
    (x z : Phase) (cap : ℝ) :
    let B := fun u => outForce χ F.E.ζ (F.E.ε N) (rr L) u-outForce χ F.E.ζ (F.E.ε N) b u
    let r := fun j : ℕ => b/(2:ℝ)^j
    ENNReal.ofReal (min cap ‖signedKernelImpulse F L B x z‖) ≤
      ∑ j∈Finset.range (k+1), ENNReal.ofReal (100*charge N/(r j)^2)*
        signedOcc F.E.φ L.I.a L.I.a L.I.b x (r j) z := by
  classical
  let q := charge N
  let r := fun j : ℕ => b/(2:ℝ)^j
  let A := fun j => signedOcc F.E.φ L.I.a L.I.a L.I.b x (r j)
  let X := fun j z => ENNReal.ofReal (100*q/(r j)^2)*A j z
  have hb0 : 0 < b := by linarith
  have hr (j : ℕ) : 0 < r j := by unfold r; positivity
  have hq : 0 ≤ q := by unfold q charge; positivity
  refine (ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans
    (signed_near_shells L χ hχ P Bs T pad Cf cf h hL ha h1 he hh hd b hb k hk x z))).trans_eq ?_
  simp only
  rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
  apply Finset.sum_congr rfl
  intro j _
  let S := {t | ‖(F.E.φ t L.I.a x).1-(F.E.φ t L.I.a z).1‖ ≤ r j}
  have hS : volume (Ioc L.I.a L.I.b ∩ S) ≠ ∞ :=
    ne_top_of_le_ne_top measure_Ioc_lt_top.ne (measure_mono inter_subset_left)
  have hEq : A j z = volume (Ioc L.I.a L.I.b ∩ S) := by
    unfold A signedOcc
    rw [← Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ:=volume))]
    let v := fun t => max L.I.a (min t L.I.b)
    have hv (t) (ht : t∈Ioc L.I.a L.I.b) : v t=t :=
      by unfold v; rw [min_eq_left ht.2,max_eq_right ht.1.le]
    let U := {t | ‖(F.E.φ (v t) L.I.a x).1-(F.E.φ (v t) L.I.a z).1‖ ≤ r j}
    have hvm : Continuous v := continuous_const.max (continuous_id.min continuous_const)
    have hvb (t) : v t∈Icc L.I.a L.I.b := ⟨le_max_left _ _,max_le hL.order (min_le_right _ _)⟩
    have hhφ := visit_flow_continuous_on_clock h.env.flow ha v hvm (fun t => h1 (hvb t))
    have hhφ' (w : Phase) : Continuous (fun t => (F.E.φ (v t) L.I.a w).1) :=
      (hhφ.comp (continuous_const.prodMk continuous_id)).fst
    have hUm : MeasurableSet U := measurableSet_le ((hhφ' x).sub (hhφ' z)).norm.measurable measurable_const
    calc
      _ = ∫⁻ t in Ioc L.I.a L.I.b, U.indicator (1:ℝ → ℝ≥0∞) t := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
        simp [Set.indicator,U,hv t ht,norm_sub_rev]
      _ = _ := by
        rw [lintegral_indicator_one hUm,Measure.restrict_apply hUm,inter_comm U]
        congr 1
        ext t
        simp only [mem_inter_iff,U,S,mem_setOf_eq]
        constructor <;> rintro ⟨ht,hu⟩ <;> exact ⟨ht,by simpa only [hv t ht] using hu⟩
  change ENNReal.ofReal (100*q*((1/(r j)^2)*volume.real (Ioc L.I.a L.I.b ∩ S))) = X j z
  rw [←mul_assoc,ENNReal.ofReal_mul (by positivity),measureReal_def,ENNReal.ofReal_toReal hS,← hEq]
  unfold X
  ring_nf

end ChaosF.S7

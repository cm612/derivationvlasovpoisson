module

public import ChaosF.Section7.Proofs.OutOHatMassDefs
public import ChaosF.Section7.Proofs.ArrHatMixLaw
public import ChaosF.Section7.Proofs.ArrHatHits
public import ChaosF.Section7.Proofs.HatTestsPairMeas
public import ChaosF.Section7.Proofs.ArrProbeDisjoint
public import ChaosF.Section7.Proofs.CurShiftJointMaps
public import ChaosF.Section6.Proofs.OffsetDensity

/-! # Joint-law comparison for a fixed disjoint family -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical Metric
open scoped ENNReal

variable {N k : ℕ} {F : Pred} {L : Restart N} {Bs : ℕ → ℝ} {χ : ℝ → ℝ} {r : ℝ}

theorem out_o_hat_bcond {P : Prof} {T pad Cf cf Λ : ℝ}
    (h : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2) (hR : 32 * scRf N ≤ scBf N)
    (hr : 2*r ≤ scRf N/2)
    (hprob : ∀ z, IsProbabilityMeasure (F.offLaw N L.I.a z))
    (hu : ∀ z, F.offLaw N L.I.a z {ξ | 1 < ‖ξ‖} = 0)
    (M : Fin k → Fin 2 → Fin N) (hM : Function.Injective (Function.uncurry M))
    (J : Finset (Fin N)) (Q Q' : Config N → (Fin 2 → Phase) → Prop)
    (hJ : ∀ X Y : Config N, (∀ i ∈ J, X i = Y i) → Q' X = Q' Y)
    (hq : ∀ X w (ξ : Pos), ‖ξ‖ ≤ 3 → Q X w → Q' X (Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2)))
    (p : arr_hat_Space N) (hp : ∀ e, out_o_hat_event F L Bs χ r J Q (M e) p) :
    arr_hat_cond F L.I.a (Finset.univ.image fun e => M e 1)
      {x | ∀ e, (fun a => shift x.1 x.2 (M e a)) ∈ arr_probe_coarse N F L.I.a L.I.b L.T' (Q' (shift x.1 x.2))} p = 1 := by
  letI : ∀ i, IsProbabilityMeasure (F.offLaw N L.I.a (p.1 i)) := fun i => hprob _
  unfold arr_hat_cond
  rw [← measure_univ (μ := Measure.pi fun i => F.offLaw N L.I.a (p.1 i))]
  apply measure_congr
  filter_upwards [op_unit_ae (ν := fun i => F.offLaw N L.I.a (p.1 i)) (fun i => hu _)] with η hη
  refine ⟨fun _ => mem_univ _, fun _ e => ?_⟩
  obtain ⟨hξ,hg,hv,H,_⟩ := hp e
  let S := Finset.univ.image fun d => M d 1
  have ha (i) : ‖arr_hat_mix S p.2 η i‖ ≤ 1 := by
    unfold arr_hat_mix
    split <;> [exact hη i;exact hξ i]
  refine ⟨?_,arr_hat_coarse_pair h hL hexp hR hr p.1 p.2 _ hξ ha _ _ hg hv⟩
  have hfix : Q' (shift p.1 (arr_hat_mix S p.2 η)) = Q' (shift p.1 p.2) := by
    apply hJ
    intro i hi
    have hn : i ∉ S := by
      intro hm
      obtain ⟨d, _, hd⟩ := Finset.mem_image.mp hm
      exact (hp d).2.2.2.2 1 (hd.symm ▸ hi)
    simp only [shift, arr_hat_mix, ite_eq_right hn]
  change Q' (shift p.1 (arr_hat_mix S p.2 η)) (fun a => shift p.1 (arr_hat_mix S p.2 η) (M e a))
  rw [hfix]
  unfold S
  rw [arr_hat_update M hM]
  exact hq _ _ _ ((norm_sub_le _ _).trans (by linarith [hξ (M e 1),hη (M e 1)])) H

end ChaosF.Proofs

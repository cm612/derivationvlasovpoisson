module

public import ChaosF.Section7.Proofs.SignedNearShells
public import ChaosF.Section7.Proofs.SignedReferenceSpeed
public import ChaosF.Section7.Proofs.SignedTubeAggregate

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 Classical
open scoped ENNReal

/-- The near-source norm is dominated by its sum of dyadic tube prices.
The time integral contributes the dwell factor `r/u`; the pointwise
force contributes `1/r²`. This is the actual envelope entering the
replacement calculation. -/
theorem signed_near_tube_envelope {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (hχ : RepulsiveChaos.RadialCutoff χ) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ)
    (ha : L.I.a ∈ paddedWindow F.E.T pad)
    (hW : Icc L.I.a (L.I.a+L.I.h) ⊆ paddedWindow F.E.T pad)
    (hsmall : Cf*L.I.h^2 ≤ 1/24)
    (hε : 0 < F.E.ε N) (hh : 0 < L.I.h) (hd : 0 < rr L)
    (y : ℝ) (hy : 2*rr L ≤ y) (K : ℕ) (hK : y/rr L ≤ (2:ℝ)^K)
    (R : ℝ) (z w : Phase) (hz : ‖z.2‖ ≤ R) (hw : ‖w.2‖ ≤ R)
    (V : ℕ → ℕ) (hv : ∀ k∈Finset.range (K+1),
      2*(R+Cf*L.I.h) ≤ (2:ℝ)^(V k)*(y/(2:ℝ)^k/L.I.h)) :
    let r := fun k : ℕ => y/(2:ℝ)^k
    let U := fun k => (Finset.range (V k+1)).image (fun j => (2:ℝ)^j*(r k/L.I.h))
    let hit := fun k u => ∃ t∈Icc L.I.a (L.I.a+L.I.h),
      ‖(F.E.φ t L.I.a z).1-(F.E.φ t L.I.a w).1‖ ≤ r k ∧
      ‖(F.E.φ t L.I.a z).2-(F.E.φ t L.I.a w).2‖ ≤ u
    let B := fun x => outForce χ F.E.ζ (F.E.ε N) (rr L) x-outForce χ F.E.ζ (F.E.ε N) y x
    ∀ cap : ℝ, 0 ≤ cap →
      min cap ‖signedKernelImpulse F L B z w‖ ≤
        ∑ k∈Finset.range (K+1), ∑ u∈U k,
          if hit k u then min cap (1600*charge N/(r k*u)) else 0 := by
  let r := fun k : ℕ => y/(2:ℝ)^k
  let U := fun k => (Finset.range (V k+1)).image (fun j => (2:ℝ)^j*(r k/L.I.h))
  let hit := fun k u => ∃ t∈Icc L.I.a (L.I.a+L.I.h),
      ‖(F.E.φ t L.I.a z).1-(F.E.φ t L.I.a w).1‖ ≤ r k ∧
      ‖(F.E.φ t L.I.a z).2-(F.E.φ t L.I.a w).2‖ ≤ u
  let I := Finset.range (K+1)
  let q := charge N
  let B := fun x => outForce χ F.E.ζ (F.E.ε N) (rr L) x-outForce χ F.E.ζ (F.E.ε N) y x
  have hy0 : 0 < y := by linarith
  have hq : 0 ≤ q := by unfold q charge; positivity
  have hr (k) : 0 < r k := by unfold r; positivity
  have hu (k u) (hu : u∈U k) : 0 < u := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
    positivity
  have hl : L.I.b ≤ L.I.a+L.I.h := by linarith [hL.len]
  have hW' : Icc L.I.a L.I.b ⊆ paddedWindow F.E.T pad := (Icc_subset_Icc le_rfl hl).trans hW
  have hNear := signed_near_shells L χ hχ P Bs T pad Cf cf h hL ha hW' hε hh hd y hy K hK z w
  let occ := fun k => {t ∈ Ioc L.I.a L.I.b | ‖(F.E.φ t L.I.a z).1-(F.E.φ t L.I.a w).1‖ ≤ r k}
  have hOcc (k) (hk : k∈I) : volume.real (occ k) ≤
      ∑ u∈U k, if hit k u then 16*r k/u else 0 := by
    have hh' := signed_reference_class_occupation h.env.data h.env.flow ha hW hL.order hl hh
      (hr k) hsmall z w hz hw (V k) (hv k hk)
    have hm : volume (occ k) ≤ ENNReal.ofReal (∑ u∈U k, if hit k u then 16*r k/u else 0) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      · refine hh'.trans_eq ?_
        apply Finset.sum_congr rfl
        intro u hu'
        change (if hit k u then ENNReal.ofReal (16*r k/u) else 0) =
          ENNReal.ofReal (if hit k u then 16*r k/u else 0)
        split_ifs <;> simp
      · intro u hu'
        split_ifs <;> have := hu k u hu' <;> positivity
    have hfin : volume (occ k) ≠ ∞ := ne_top_of_le_ne_top measure_Ioc_lt_top.ne
      (measure_mono (fun _ hw' => hw'.1))
    have hpos : 0 ≤ ∑ u∈U k, if hit k u then 16*r k/u else 0 := by
      apply Finset.sum_nonneg
      intro u hu'
      have := hu k u hu'
      split_ifs <;> positivity
    have hc := (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).mpr hm
    rwa [ENNReal.toReal_ofReal hpos] at hc
  let price := fun k u => if hit k u then 1600*q/(r k*u) else 0
  have hn (k u) (hu' : u∈U k) : 0 ≤ price k u := by
    unfold price
    have := hu k u hu'
    split_ifs <;> positivity
  have hdom : ‖signedKernelImpulse F L B z w‖ ≤ ∑ k∈I, ∑ u∈U k, price k u := by
    change ‖signedKernelImpulse F L B z w‖ ≤ _
    refine hNear.trans ?_
    change 100*q*∑ k∈I, (1/(r k)^2)*volume.real (occ k) ≤ _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hOcc k hk) (by positivity)) (by positivity)).trans_eq ?_
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu'
    unfold price
    split_ifs with hh'
    · field_simp [(hr k).ne',(hu k u hu').ne']
      <;> ring
    · ring
  dsimp only
  intro cap hcap
  change min cap ‖signedKernelImpulse F L B z w‖ ≤ _
  refine (min_le_min le_rfl hdom).trans ((signed_min_sum_le I _ cap hcap
    (fun k _ => Finset.sum_nonneg fun u hu' => hn k u hu')).trans ?_)
  apply Finset.sum_le_sum
  intro k _
  refine (signed_min_sum_le (U k) (price k) cap hcap (hn k)).trans_eq ?_
  apply Finset.sum_congr rfl
  intro u hu'
  change min cap (price k u) = (if hit k u then min cap (1600*q/(r k*u)) else 0)
  unfold price
  split_ifs <;> simp [min_eq_right hcap]

end ChaosF.S7

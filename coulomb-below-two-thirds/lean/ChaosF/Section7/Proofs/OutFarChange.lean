module

public import ChaosF.Section7.Proofs.OutFarModulus
public import ChaosF.Section7.Proofs.OutFarSpeed
public import ChaosF.Section7.Proofs.OutFarRow
public import ChaosF.Section2.Proofs.LikCharacteristicsTransport

/-! # The variation of a far row over a single mesh interval -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set
open RepulsiveChaos (markLaw markLaw_facts)
open scoped ENNReal

lemma out_mark_preserve {N : ℕ} {E : Env} {pad Cf cf s u : ℝ}
    (hE : E.Good pad Cf cf) (hs : s ∈ paddedWindow E.T pad) (hu : u ∈ paddedWindow E.T pad)
    (i : Fin N) :
    MeasurePreserving (fun Z : Config N => E.φ u s (Z i)) (productLaw E.f s N) (markLaw E.f u) := by
  obtain ⟨hprob, heq⟩ := markLaw_facts hE.data.toRepulsive u hu
  let _ := hprob
  have he : MeasurePreserving (fun Z : Config N => Z i) (productLaw E.f u N) (markLaw E.f u) := by
    rw [heq N]
    exact measurePreserving_eval (fun _ : Fin N => markLaw E.f u) i
  exact he.comp (characteristics_transport_proof hE.data hE.flow N hu hs)

lemma out_in_pad {E : Env} {pad Cf cf u : ℝ} (hE : E.Good pad Cf cf)
    (hu : u ∈ Icc 0 E.T) : u ∈ paddedWindow E.T pad :=
  ⟨by linarith [hu.1, hE.data.pad_pos], by linarith [hu.2, hE.data.pad_pos]⟩

noncomputable def out_bias_constant (Cf cf : ℝ) :=
  |3 * RepulsiveChaos.ballVol * RepulsiveChaos.rhoBound Cf cf + 2 * Cf|

theorem out_far_change {N : ℕ} {χ : ℝ → ℝ} (hχ : RadialCutoff χ)
    {E : Env} {pad Cf cf s u v d C : ℝ} (hE : E.Good pad Cf cf) (hs : s ∈ Icc 0 E.T)
    (hu : u ∈ Icc 0 E.T) (hv : v ∈ Icc 0 E.T) (huv : |u - v| ≤ (N : ℝ) ^ (-10 : ℝ))
    (hN : 2 ≤ N) (hlarge : 1 + Cf * E.T ≤ (N : ℝ)) (hd : charge N ≤ d)
    (hεd : E.ε N ≤ d / 16) (hC : 0 ≤ C)
    (hlip : ∀ x y : Pos, ‖x - y‖ ≤ d / 8 →
      ‖outForce χ E.ζ (E.ε N) d x - outForce χ E.ζ (E.ε N) d y‖ ≤ C * ‖x - y‖ / d ^ 3)
    {G : Set (Config N)} (hG : MeasurableSet G) (hbad : (productLaw E.f s N).real Gᶜ ≤ d ^ 3)
    (hspeed : ∀ Z ∈ G, ∀ i, ‖(Z i).2‖ ≤ (N : ℝ) ^ (2 : ℕ)) (Z : Config N) (hZ : Z ∈ G)
    (i : Fin N) :
    let R := fun t => outRow (outForce χ E.ζ (E.ε N) d) E.f t
      (fun j => E.φ t s (Z j)) Finset.univ i
    ‖R u - R v‖ ≤ (4 * out_bias_constant Cf cf + 4 * C + 32) * d := by
  intro R
  let q := charge N
  let X := fun (t : ℝ) (W : Config N) (j : Fin N) => E.φ t s (W j)
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hn : (0 : ℝ) < N := by linarith
  have hq : 0 < q := inv_pos.mpr hn
  have hq2 : q ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) h2
  have hdp : 0 < d := hq.trans_le hd
  have hε : 0 < E.ε N := Real.rpow_pos_of_pos hn _
  have hdist (W : Config N) (hw : W ∈ G) (j : Fin N) :
      ‖(X u W j).1 - (X v W j).1‖ ≤ q ^ 5 := by
    refine (out_path_modulus hE hs hlarge _ (hspeed W hw j) hu hv huv).trans_eq ?_
    rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn.le,
      Real.rpow_natCast, ← inv_pow]; rfl
  have hp := out_in_pad hE hs
  have hup := out_in_pad hE hu
  have hvp := out_in_pad hE hv
  haveI : IsProbabilityMeasure (productLaw E.f s N) := by
    obtain ⟨hprob, heq⟩ := markLaw_facts hE.data.toRepulsive s hp
    let _ := hprob
    rw [heq N]
    infer_instance
  have hm := out_kernel_mean (out_mark_preserve hE hp hup i) (out_mark_preserve hE hp hvp i)
    hG hdp (show 0 ≤ 2 * C by positivity) hbad (xt_out_meas hχ hE.cut hε d)
    (fun x => (xt_out_le hχ hE.cut hε hdp x).2)
    (x := (X u Z i).1) (y := (X v Z i).1) (fun W hw =>
      out_pair_small hq hq2 hd hC hlip (hdist Z hZ i) (hdist W hw i))
  let S := fun t => ∑ j ∈ Finset.univ.erase i,
    xt_cen χ E.ζ (E.ε N) d q (markLaw E.f t) (X t Z i).1 (X t Z j)
  have hS : ‖S u - S v‖ ≤ 2 * C * d + (2 * C + 32) * d :=
    out_cen_change hN χ E.ζ (E.ε N) d _ _ (X u Z) (X v Z) i
      (by positivity) (fun j => out_pair_small hq hq2 hd hC hlip (hdist Z hZ i) (hdist Z hZ j)) hm
  have hb (t : ℝ) (ht : t ∈ paddedWindow E.T pad) :
      ‖R t - S t‖ ≤ out_bias_constant Cf cf * (2 * d) := by
    refine (xt_row_bias hE.data ht hχ hE.cut hε hεd hdp hN (X t Z) Finset.univ i).trans ?_
    exact mul_le_mul (le_abs_self _) (by change d + q ≤ 2 * d; change q ≤ d at hd; linarith)
      (by positivity) (abs_nonneg _)
  calc
    _ = ‖(R u - S u) + (S u - S v) + (S v - R v)‖ := by
      congr 1
      abel
    _ ≤ ‖R u - S u‖ + ‖S u - S v‖ + ‖S v - R v‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ _ := by rw [norm_sub_rev (S v)]; linarith [hb u hup, hb v hvp]

end ChaosF.Proofs

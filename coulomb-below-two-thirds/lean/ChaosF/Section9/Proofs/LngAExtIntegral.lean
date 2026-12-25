module

public import ChaosF.Section9.Proofs.LngAExtCompare
public import ChaosF.Section9.Proofs.LngAExtDeferred
public import ChaosF.Section9.Proofs.LngBExtPre

/-! # Integrated comparison for the moving exterior -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set MeasureTheory Classical

theorem lngA_ext_integral {N : ℕ} (hN : 2 ≤ N) {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (D : Block N) (hD : Physical D T pad f) (H : Entries N) (hh : IsHistory D H)
    (E : Env) (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ)
    (he : D = longBlock E Z te g D.k D.O) {n : ℕ} {t : ℝ} (ht : Current D H n t) :
    let A := fun u => lngB_ext_env E Z (before D H n) (oldU R E Z te D u) (D.t₀ + u)
    IntervalIntegrable A volume 0 t →
      extB D H t ≤ deferred R E Z te D H t + (∫ u in (0:ℝ)..t, A u) +
        ∑ i ∈ before D H n, ∫ u in (0:ℝ)..t, lngA_ext_tail D i u := by
  intro A hA
  let B := before D H n
  let G := fun u => ∑ i ∈ cur D H u, ∑ j ∈ Finset.univ.filter (fun j => j ∉ cur D H u), D.F u i j
  let J := fun u => ∑ i ∈ oldU R E Z te D u \ cur D H u,
    ∑ j ∈ Finset.univ.filter (fun j => j ∉ grp D i ∧ D.r u i j ≤ sc xb N), D.F u i j
  have hs : t ∈ Icc 0 D.tf := ⟨ht.2.1,ht.2.2.1⟩
  have hJ : IntervalIntegrable J volume 0 t := lngA_ext_deferred hN D hD H R E Z te t hs
  have hG : IntervalIntegrable G volume 0 t := lngB_extB_integrable hN D hD H hs
  have hL (i : Fin N) (_ : i ∈ B) : IntervalIntegrable (lngA_ext_tail D i) volume 0 t :=
    (lngA_ext_tail_int hN D hD i hs).1
  have hsum : IntervalIntegrable (fun u => ∑ i ∈ B, lngA_ext_tail D i u) volume 0 t := by
    have heq : (∑ i ∈ B, lngA_ext_tail D i) = fun u => ∑ i ∈ B, lngA_ext_tail D i u := by
      funext u
      exact Finset.sum_apply u B (lngA_ext_tail D)
    rw [← heq]
    exact IntervalIntegrable.sum B hL
  have hcomp : (∫ u in (0:ℝ)..t, G u) ≤
      ∫ u in (0:ℝ)..t, J u + A u + ∑ i ∈ B, lngA_ext_tail D i u := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hs.1 hG ((hJ.add hA).add hsum)
    intro u hu
    exact lngA_ext_compare hN D H hh hD.omitted ht hu.1.le hu.2 (oldU R E Z te D u) E Z te g he
  rw [intervalIntegral.integral_add (hJ.add hA) hsum, intervalIntegral.integral_add hJ hA,
    intervalIntegral.integral_finsetSum hL] at hcomp
  exact hcomp

end ChaosF.Proofs

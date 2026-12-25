module

public import ChaosF.Section7.Proofs.OutAuxPartition
public import ChaosF.Section7.Proofs.OutInheritedSet
public import ChaosF.Section4.Proofs.FdiffInnerGrid
public import Mathlib.Algebra.Order.Floor.Semifield

/-! Inheritance on auxiliary steps from their constituent inner lists. -/

@[expose] public section

namespace ChaosF.Proofs

open Set S7

private lemma out_aux_inner_block (T : ℝ) (N j jo : ℕ) (hl : 0 < innerLen T N)
    (ho : 0 < nOuter T N) (hi : 0 < nInner T N)
    (hb : blockLen T N = nOuter T N * outerLen T N)
    (he : outerLen T N = nInner T N * innerLen T N) (hj : j / nInner T N = jo) :
    ⌊startOf (innerLen T N) j / blockLen T N⌋₊ =
      ⌊startOf (outerLen T N) jo / blockLen T N⌋₊ := by
  have houter : 0 < outerLen T N := by rw [he]; positivity
  have hb' : blockLen T N = ((nInner T N * nOuter T N : ℕ) : ℝ) * innerLen T N := by
    rw [hb, he, Nat.cast_mul]
    ring
  have hcast : (j : ℝ) * innerLen T N / blockLen T N =
      (j : ℝ) / ((nInner T N * nOuter T N : ℕ) : ℝ) := by
    rw [hb']
    field_simp
  have hout : (jo : ℝ) * outerLen T N / blockLen T N = (jo : ℝ) / (nOuter T N : ℝ) := by
    rw [hb]
    field_simp
  rw [startOf, startOf, hcast, hout, Nat.floor_div_eq_div, Nat.floor_div_eq_div,
    ← Nat.div_div_eq_div_mul, hj]

theorem out_aux_inherit (T pad Cf cf Cl : ℝ) (hCl : 0 < Cl) (ml m₁ : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N ≥ N₀, 2 ≤ N → ∀ Z : ℝ → Config N, E.Solution Z →
      ∀ (R : Run N) (te : ℝ) (jo k : ℕ), te ∈ obsMesh T N →
        jo < nSteps (outerLen T N) te →
        (auxStep R E Z te ∅ jo k).a < (auxStep R E Z te ∅ jo k).b →
        (∀ J I, IsLong R E Z te J jo I → I.InTime T ∧ likelihoodScale N * (I.h / scH N) ≤ I.P) →
        ∀ (χ : ℝ → ℝ) (c₀ : ℝ),
        (∀ j < nSteps (innerLen T N) te, ∃ S₀ : Finset (Fin N),
          StepList (R.inner E Z te j) E χ Z c₀ (Cl * logScale N ^ ml) m₁ S₀) →
        ∃ J : Finset (Fin N), Inherited E Z (auxStep R E Z te J jo k)
          (outU R E Z te jo) c (C * logScale N ^ m) := by
  classical
  by_cases hT : 0 < T
  swap
  · exact ⟨1, 1, one_pos, one_pos, 0, 0, fun E hE hET => (hT (hET ▸ hE.data.T_pos)).elim⟩
  obtain ⟨Np, hpart⟩ := partition_lengths_proof T hT
  obtain ⟨Na, haux⟩ := out_aux_partition T hT
  obtain ⟨c, C, hc, hC, m, Ni, hInherit⟩ := out_inherited_set T pad Cf cf (Cl + 1) ml m₁
  refine ⟨c, C, hc, hC, m, max Np (max Na Ni), ?_⟩
  intro E hE hET N hN hN2 Z hZ R te jo k hte hjo hspan hallow χ c₀ hInner
  let I := auxStep R E Z te ∅ jo k
  let U := outU R E Z te jo
  let j (e : ℕ) := jo * nInner T N + k * nAux T N + e
  let A (e : ℕ) := R.inner E Z te (j e)
  obtain ⟨hno, hni⟩ := max_le_iff.mp ((le_max_right _ _).trans hN)
  obtain ⟨hOuter, hInnerPos, _, _, _, hInnerLen, _, hBlockLen, hOuterLen⟩ :=
    hpart N ((le_max_left _ _).trans hN)
  obtain ⟨n, hn, hcount, ha, hb, hadj, hj⟩ :=
    haux N hno hN2 R E Z te jo k hET hjo hspan
  have hjoE : jo < nSteps (outerLen E.T N) te := by rwa [hET]
  obtain ⟨ht, hP⟩ := hallow ∅ I (IsLong.aux k hjoE hspan)
  have hte' : te ∈ Icc 0 T := by
    obtain ⟨l, rfl⟩ := hte
    exact ⟨le_min hT.le (by positivity), min_le_left _ _⟩
  have hℓ : 0 < innerLen T N :=
    (half_pos (powScale_pos _ (by omega))).trans_le hInnerLen.1
  have hlocal (e : ℕ) (he : e < n) := hInner (j e) (hj e he).1
  choose! S hS using hlocal
  let L := logScale N ^ ml
  have hL : 1 ≤ L := one_le_pow₀ (st_logScale_one hN2)
  have hcoeff : Cl * L ≤ (Cl + 1) * L := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hbig : 1 ≤ (Cl + 1) * L := (show 1 ≤ Cl + 1 by linarith).trans
    (le_mul_of_one_le_right (by positivity) hL)
  have hq (i : ℕ) : 0 ≤ (R.inner E Z te i).P := by
    change 0 ≤ likelihoodScale N + (((R.inner E Z te i).touched Z).card : ℝ)
    unfold likelihoodScale
    positivity
  have hD : scd1 N ≤ scd N := by
    unfold scd1 scd powScale
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega))
      (by norm_num [eta])
  let B := (Finset.range (nSteps (innerLen T N) te)).filter
    (fun i => i / nInner T N = jo ∧ (i % nInner T N) / nAux T N = k)
  have hbij : (Finset.range n).image j ⊆ B := by
    intro i hi
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi
    have h := hj e (Finset.mem_range.mp he)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h.1, h.2⟩
  have hsumB : (∑ e ∈ Finset.range n, (A e).P) ≤ ∑ i ∈ B, (R.inner E Z te i).P := by
    calc
      _ = ∑ i ∈ (Finset.range n).image j, (R.inner E Z te i).P :=
        (Finset.sum_image (show Set.InjOn j (Finset.range n : Set ℕ) from
          fun e _ e' _ he => by dsimp [j] at he; omega)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hbij (fun i _ _ => hq i)
  have hsum : (∑ e ∈ Finset.range n, (A e).P) ≤ (Cl + 1) * L * I.P := by
    have hbase : 0 ≤ likelihoodScale N * (scHm N / scH N) := by
      unfold likelihoodScale scHm scH powScale
      positivity
    have hP' : I.P = likelihoodScale N * (scHm N / scH N) + ∑ i ∈ B, (R.inner E Z te i).P := by
      simp only [I, auxStep, hET, B]
    have hP0 := hbase.trans hP
    calc
      _ ≤ ∑ i ∈ B, (R.inner E Z te i).P := hsumB
      _ ≤ I.P := by rw [hP']; linarith only [hbase]
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hbig hP0
  have hdata (e : ℕ) (he : e < n) : (A e).h = scH N ∧ scd1 N ≤ (A e).d ∧
      (A e).InTime T ∧ U ⊆ (A e).J ∧ (A e).IsList Z ((Cl + 1) * L) m₁ (S e) ∧
      ∀ back, ∃ s : Fin N → ℝ, (∀ i ∈ S e, ∀ u ∈ Icc (A e).a (A e).b,
        ‖(A e).dev E Z back u i‖ ≤ s i) ∧ ∑ i ∈ S e, s i ^ 2 ≤ (Cl + 1) * L * scH N := by
    have hAt : (A e).InTime T := by
      have h := fdiff_canon_time T hℓ hInnerLen.2 te hte' (j e) (hj e he).1
      exact ⟨by simpa only [A, Run.inner, Run.bare, hET, fdiffCanon] using h.start,
        by simpa only [A, Run.inner, Run.bare, hET, fdiffCanon] using h.order,
        by simpa only [A, Run.inner, Run.bare, hET, fdiffCanon] using h.stop,
        by simpa only [A, Run.inner, Run.bare, hET, fdiffCanon] using h.length⟩
    have hJ : U = (A e).J := by
      dsimp only [U, outU, A, Run.inner, Run.bare]
      rw [hET, out_aux_inner_block T N (j e) jo hℓ (by omega) (by omega)
        hBlockLen hOuterLen (hj e he).2.1]
    have hlist := (hS e he).contact.list
    refine ⟨rfl, hD, hAt, hJ ▸ Finset.Subset.rfl, ?_, ?_⟩
    · exact ⟨hlist.closed, hlist.avoid, hlist.bounded, hlist.speed,
        hlist.missing.trans (mul_le_mul_of_nonneg_right hcoeff (hq _))⟩
    · intro back
      obtain ⟨s, hdev, hs⟩ := (hS e he).square back
      exact ⟨s, hdev, hs.trans (mul_le_mul_of_nonneg_right hcoeff (powScale_pos _ (by omega : 0 < N)).le)⟩
  obtain ⟨J, _, hInherited⟩ := hInherit E hE hET N hni hN2 Z hZ I U (scH N) ht rfl
    (Or.inl ⟨rfl, rfl⟩) hP n A S hn hcount ha hb hadj hsum hdata
  exact ⟨J, hInherited⟩

end ChaosF.Proofs

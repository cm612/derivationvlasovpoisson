module

public import ChaosF.Section9.Proofs.LngALateDifference
public import ChaosF.Section9.Proofs.LngCPartRegular
public import ChaosF.Section9.Proofs.LngBExtSplit

/-! # A large post-stopping impulse forces a large family at one speed -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set MeasureTheory Classical

private lemma lngA_late_velocity_range {z : ℝ} (hz : z ∈ Icc xe xD) :
    xr ≤ xVp z ∧ xVp z ≤ 0 := by
  obtain ⟨h₁,h₂⟩ := hz
  norm_num [xVp, lev, xr, xD, xe, eta] at h₁ h₂ ⊢
  constructor <;> linarith

theorem lngA_late_impulse :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2≤N → ∀ {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N),
    Physical D T pad f → ∀ H : Entries N, IsHistory D H → lngC_PartRegular D H →
    ∀ i, i∉D.O → ∀ y ∈ Icc xe xD, ∀ t ∈ Icc 0 D.tf, t ≤ entry D H i →
    let X := sc (xVp y) N / logScale N
    sc (-lngC_part_δ) N*sc y N < partI D H (fun _ => D.tf+1) X t i - partI D H (stopD D H) X t i →
    ∃ z ∈ Icc xe xD, y ≤ z ∧ z ≤ y+lngC_part_δ ∧ ∃ x ∈ Icc 0 (-xVp z),
      3*sc (261/1000+z-x-100*lngC_part_δ) N <
        ((Finset.univ.filter fun j => ∃ u ∈ Icc 0 t, j∈lngA_late_set D H i X u ∧
          D.w u i j ≤ sc (-x+2*lngC_part_δ) N).card:ℝ) := by
  have hd := lngC_part_δ_pos
  obtain ⟨B, hB, hBcover⟩ := lngC_part_grid xe xD lngC_part_δ hd
  have hGex (z : ℝ) (_ : z ∈ B) := lngC_part_grid 0 (-xVp z) lngC_part_δ hd
  choose! G hG hGcover using hGex
  choose n hn using fun z : ℝ => lngC_part_sum (G z)
  obtain ⟨nlog, hnlog⟩ := rf_polylog 1 (lngC_part_δ/2) 1 (by positivity)
  refine ⟨B.sup n + nlog, ?_⟩
  intro N hN₀ hN T pad f D hD H hH R i hi y hy t ht he X himp
  obtain ⟨z, hzB, hyz, hzy⟩ := hBcover y hy
  have hz := hB z hzB
  refine ⟨z, hz, hyz, hzy, ?_⟩
  by_contra hbad
  have hlog₀ : 0 < logScale N := zero_lt_one.trans_le (rf_one_le_log hN)
  have hlog : logScale N ≤ sc (lngC_part_δ/2) N := by
    simpa only [one_mul, pow_one, sc] using hnlog N (by omega)
  have hlo : sc (xVp z-lngC_part_δ) N ≤ X :=
    (lngA_part_level hN hlog₀ hlog y z hy hz hyz hzy).2.2
  have hv := lngA_late_velocity_range hz
  let V := lngA_late_set D H i X
  let W (x : ℝ) := sc (-x-2*lngC_part_δ) N
  let F (x : ℝ) := Finset.univ.filter fun j => ∃ u ∈ Icc 0 t,
    j ∈ V u ∧ W x ≤ D.w u i j ∧ D.w u i j ≤ sc (-x+2*lngC_part_δ) N
  have hcard (x : ℝ) (hx : x ∈ G z) :
      ((F x).card:ℝ) ≤ 3*sc (261/1000+z-x-100*lngC_part_δ) N := by
    apply le_of_not_gt
    intro hbig
    apply hbad
    refine ⟨x, hG z hzB x hx, hbig.trans_le ?_⟩
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro j hj
    obtain ⟨u, hu, hj', _, hh⟩ := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,hu,hj',hh⟩
  have hsub : Icc 0 t ⊆ Icc 0 D.tf := Icc_subset_Icc_right ht.2
  have hentry (u : ℝ) (hu : u ∈ Icc 0 t) (j : Fin N) (hj : j ∈ V u) :
      j ∉ D.O ∧ u ≤ entry D H j ∧ X ≤ D.w u i j := by
    have hp := (Finset.mem_filter.mp hj).2
    have hj' := lngB_entry_of_not_mem_cur D H (hsub hu) hp.2.1
    refine ⟨?_, hj'.le, hp.2.2.2.2⟩
    intro hjO
    have : u < 0 := by simpa only [entry, ite_eq_left hjO] using hj'
    exact hu.1.not_gt this
  have hmin (x : ℝ) (hx : x ∈ G z) : sc (xr-2*lngC_part_δ) N / 8 ≤ W x / 8 :=
    div_le_div_of_nonneg_right (dps_sc_mono (by omega) (by linarith only [(hG z hzB x hx).2,hv.1]))
      (by norm_num)
  have hint : (∫ u in (0:ℝ)..t, ∑ j∈V u, D.F u i j) ≤
      ∑ x ∈ G z, ((F x).card:ℝ)*(32*Real.pi*(charge N/D.ε)/W x) := by
    refine lngC_part_integral hN D hD i t ht V (entry D H)
      (lngA_entry_nonneg D hD.range.1 H hH.range) (G z) F W (fun x _ => dps_sc_pos hN _) ?_ ?_ ?_ ?_
    · intro u hu j hj
      obtain ⟨hjO, hej, hw⟩ := hentry u hu j hj
      have hm := R.speed u (hsub hu) i j hi hjO (hu.2.trans he) hej
      have hp := hlo.trans hw
      rw [show xVp z-lngC_part_δ = -(-xVp z)-lngC_part_δ by ring] at hp
      obtain ⟨x, hx, hx₀, hx₁⟩ := lngA_part_speed hN (-xVp z) (neg_nonneg.mpr hv.2)
        (G z) (hGcover z hzB) _ hp hm
      exact ⟨hej,x,hx,Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,hu,hj,hx₀,hx₁⟩⟩
    · intro x hx u hu
      exact (R.motion u (hsub hu) i (hu.2.trans he)).trans (hmin x hx)
    · intro x hx j _ u hu
      exact (R.motion u (hsub ⟨hu.1, hu.2.trans (min_le_left _ _)⟩) j
        (hu.2.trans (min_le_right _ _))).trans (hmin x hx)
    · intro x hx j hj
      obtain ⟨u,hu,hj',hw,_⟩ := (Finset.mem_filter.mp hj).2
      exact ⟨u,⟨hu.1,le_min hu.2 (hentry u hu j hj').2.1⟩,hw⟩
  have hsmall : (∑ x ∈ G z, ((F x).card:ℝ)*(32*Real.pi*(charge N/D.ε)/W x)) ≤
      sc (-lngC_part_δ) N * sc y N :=
    hn z N ((Finset.le_sup (f := n) hzB).trans (by omega)) hN D hD.beta
      (261/1000+z) y (by linarith) F hcard
  rw [lngA_late_difference hN D hD H hH i X t ht he] at himp
  exact himp.not_ge (hint.trans hsmall)

end ChaosF.Proofs

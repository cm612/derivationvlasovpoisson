module

public import RieszChaos.ProofsB.InfoGram.CosinePeriod

/-! # A uniform fraction of each fixed velocity interval lies in each slice -/

@[expose] public section
namespace RieszChaos
open Set MeasureTheory
open scoped ENNReal

/-- When the interval spans at least four periods, either cosine sign slice
occupies at least 1/48 of it, uniformly over endpoint phase and frequency. -/
theorem infoGram_cosine_mass (neg : Bool) {L a b : ℝ} (hL : 0 < L)
    (hlen : 8*Real.pi ≤ L*(b-a)) :
    ENNReal.ofReal ((b-a)/48) ≤
      volume (Icc a b ∩ {x : ℝ | 3/4 ≤ (if neg then -1 else 1 : ℝ)*Real.cos (L*x)}) := by
  let P := 2*Real.pi
  let o := infoGram_cosOffset neg
  let R := L*(b-a)/P
  let k : ℤ := ⌈L*a/P⌉
  let m : ℕ := ⌊R/2⌋₊
  have hP : 0 < P := by dsimp [P]; positivity
  have ho₀ : 0 ≤ o := by cases neg <;> simp [o,infoGram_cosOffset,Real.pi_pos.le]
  have ho₁ : o+Real.pi/6 < P := by
    cases neg <;> simp [o,infoGram_cosOffset,P] <;> linarith [Real.pi_pos]
  have hR : 4 ≤ R := by
    dsimp [R]
    apply (le_div_iff₀ hP).2
    dsimp [P]
    linarith
  have hmk₁ : (m:ℝ) ≤ R/2 := Nat.floor_le (by linarith)
  have hmk₂ : R/2 < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hmk₃ : R/4 ≤ (m:ℝ) := by linarith
  have hk₀ : L*a/P ≤ (k:ℝ) := Int.le_ceil _
  have hk₁ : (k:ℝ) < L*a/P+1 := Int.ceil_lt_add_one _
  have hka : L*a ≤ (k:ℝ)*P := (div_le_iff₀ hP).1 hk₀
  have hkb : (k:ℝ)*P ≤ L*a+P := by
    have H := mul_lt_mul_of_pos_right hk₁ hP
    rw [add_mul,div_mul_cancel₀ _ hP.ne',one_mul] at H
    exact H.le
  let u : ℕ → ℝ := fun j => (((k:ℝ)+(j:ℝ))*P+o)/L
  let v : ℕ → ℝ := fun j => u j+(Real.pi/6)/L
  let I : ℕ → Set ℝ := fun j => Icc (u j) (v j)
  have hsub : (⋃ j ∈ Finset.range m, I j) ⊆
      Icc a b ∩ {x : ℝ | 3/4 ≤ (if neg then -1 else 1 : ℝ)*Real.cos (L*x)} := by
    intro x hx
    simp only [mem_iUnion, Finset.mem_range] at hx
    obtain ⟨j,hj,hxj⟩ := hx
    have hjr : (j:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast hj
    have hu : L*(u j) = ((k:ℝ)+(j:ℝ))*P+o := by
      dsimp [u]
      field_simp
    have hv : L*(v j) = ((k:ℝ)+(j:ℝ))*P+o+Real.pi/6 := by
      dsimp [v]
      rw [mul_add,hu,mul_div_cancel₀ _ hL.ne']
    have hLo := mul_le_mul_of_nonneg_left hxj.1 hL.le
    have hHi := mul_le_mul_of_nonneg_left hxj.2 hL.le
    rw [hu] at hLo
    rw [hv] at hHi
    have hzlo : L*a ≤ L*x := by nlinarith [mul_nonneg (Nat.cast_nonneg j : (0:ℝ) ≤ j) hP.le]
    have hzhi : L*x ≤ L*b := by
      have hh : ((k:ℝ)+(j:ℝ))*P+o+Real.pi/6 ≤ L*a+((m:ℝ)+1)*P := by
        nlinarith [mul_le_mul_of_nonneg_right hjr hP.le]
      have hh' : ((m:ℝ)+1)*P ≤ L*(b-a) := by
        have hr : (m:ℝ)+1 ≤ R := by linarith
        simpa only [R,div_mul_cancel₀ _ hP.ne'] using (mul_le_mul_of_nonneg_right hr hP.le)
      linarith
    refine ⟨⟨le_of_mul_le_mul_left hzlo hL,le_of_mul_le_mul_left hzhi hL⟩,?_⟩
    let s := L*x-(((k:ℝ)+(j:ℝ))*P+o)
    have hs : s ∈ Icc 0 (Real.pi/6) := ⟨sub_nonneg.mpr hLo,by dsimp [s]; linarith⟩
    have H := infoGram_cosine_period neg (k+(j:ℤ)) s hs
    have he : s+infoGram_cosOffset neg+((k+(j:ℤ):ℤ):ℝ)*(2*Real.pi) = L*x := by
      push_cast
      dsimp [s,o,P]
      ring
    rwa [he] at H
  have hsep₁ (i j : ℕ) (hlt : i < j) : Disjoint (I i) (I j) := by
    have hcast : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast hlt
    have hless : v i < u j := by
      dsimp [v,u]
      rw [← add_div,div_lt_div_iff_of_pos_right hL]
      nlinarith [mul_le_mul_of_nonneg_right hcast hP.le]
    exact Set.disjoint_left.mpr (fun x hx hy => (not_lt_of_ge (hy.1.trans hx.2)) hless)
  have hsep : (↑(Finset.range m) : Set ℕ).PairwiseDisjoint I := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hsep₁ i j h
    · exact (hsep₁ j i h).symm
  refine le_trans ?_ (measure_mono hsub)
  rw [measure_biUnion_finset hsep (fun _ _ => measurableSet_Icc)]
  have hvI (j) : volume (I j) = ENNReal.ofReal ((Real.pi/6)/L) := by
    rw [Real.volume_Icc]
    congr 1
    dsimp [I,v]
    ring
  simp only [hvI,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
  apply ENNReal.ofReal_le_ofReal
  have hvpos : 0 ≤ Real.pi/6/L := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hmk₃ hvpos)
  have hid : (R/4)*(Real.pi/6/L) = (b-a)/48 := by
    dsimp [R,P]
    field_simp [hL.ne',Real.pi_ne_zero]
    ring
  exact hid.ge

end RieszChaos

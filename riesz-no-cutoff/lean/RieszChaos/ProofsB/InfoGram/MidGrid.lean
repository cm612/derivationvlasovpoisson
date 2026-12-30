module

public import RieszChaos.Information.FixedDefs

/-! # A finite time grid staying inside the required interval -/

@[expose] public section
namespace RieszChaos
open Set

/-- The midpoint interval is covered by a grid of mesh `δ` with at
most (T/(2δ)+3) points, all inside the interval. -/
theorem infoGram_mid_grid (T δ : ℝ) (hT : 0 < T) (hδ : 0 < δ) :
    ∃ G : Finset ℝ, (∀ s ∈ G, s ∈ fixedMidTimeInterval T) ∧
      (G.card:ℝ) ≤ T/(2*δ)+3 ∧
      ∀ t ∈ fixedMidTimeInterval T, ∃ s ∈ G, |t-s| ≤ δ := by
  classical
  let n := ⌈T/(2*δ)⌉₊+1
  let d := (T/2)/(n:ℝ)
  let g (k : ℕ) := T/2 + k*d
  let G := (Finset.range (n+1)).image g
  have hn : (0:ℝ) < n := by dsimp [n]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hdN : d*(n:ℝ) = T/2 := div_mul_cancel₀ _ hn.ne'
  have hδn : T/(2*δ) ≤ n :=
    (Nat.le_ceil _).trans (by dsimp [n]; push_cast; linarith)
  have hδd : d ≤ δ := by
    apply (div_le_iff₀ hn).mpr
    have H := (div_le_iff₀ (by positivity : 0 < 2*δ)).mp hδn
    nlinarith
  refine ⟨G,?_ ,?_ ,?_⟩
  · intro s hs
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hs
    have hkn : (k:ℝ) ≤ n := by exact_mod_cast (show k ≤ n by simpa using Finset.mem_range.mp hk)
    have H := mul_le_mul_of_nonneg_right hkn hd.le
    unfold fixedMidTimeInterval
    dsimp only [g]
    exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg k) hd.le],
      by nlinarith⟩
  · have hcard : (G.card:ℝ) ≤ (n:ℝ)+1 := by
      have H : G.card ≤ n+1 := (Finset.card_image_le).trans_eq (Finset.card_range _)
      exact_mod_cast H
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ T/(2*δ) by positivity)
    dsimp [n] at hcard
    push_cast at hcard
    linarith
  · intro t ht
    have ht₀ : 0 ≤ t-T/2 := sub_nonneg.mpr ht.1
    let y := (t-T/2)/d
    have hy : 0 ≤ y := div_nonneg ht₀ hd.le
    have hyN : y ≤ n := by
      apply (div_le_iff₀ hd).mpr
      nlinarith [ht.2]
    let k := ⌊y⌋₊
    have hk : (k:ℝ) ≤ y := Nat.floor_le hy
    have hkN : k ≤ n := by exact_mod_cast hk.trans hyN
    have hk' : y < (k:ℝ)+1 := Nat.lt_floor_add_one _
    refine ⟨g k,Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (by omega),rfl⟩,?_⟩
    dsimp only [y] at hk hk'
    have hf : (k:ℝ)*d ≤ t-T/2 := (le_div_iff₀ hd).mp hk
    have hf' : t-T/2 < ((k:ℝ)+1)*d := (div_lt_iff₀ hd).mp hk'
    dsimp only [g]
    rw [abs_of_nonneg (by linarith)]
    nlinarith

end RieszChaos

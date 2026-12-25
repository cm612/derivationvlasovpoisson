module
public import ChaosF.Section4.Proofs.FrameOuterPaths
public import RepulsiveChaos.Likelihood.Outer.ExteriorTransfer

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Classical

/-- Decompose a stopped likelihood into finitely many layers of width p. -/
theorem frame_layer_index {B p L C q : ℝ} (hB : 0<B) (hp : 0<p) (hC : 0<C)
    (hL : L≤B*p) (hq : 4*C*(p+max 0 L)<q) :
    ∃ i : Fin (⌈B⌉₊+1), L≤((i.val:ℝ)+1)*p ∧ C*((i.val:ℝ)+4)*p<q := by
  let x := max 0 L/p
  have hx0 : 0≤x := div_nonneg (le_max_left _ _) hp.le
  have hxB : x≤B := (div_le_iff₀ hp).mpr (max_le (by positivity) hL)
  let i := ⌊x⌋₊
  have hi : i≤⌈B⌉₊ := (Nat.floor_mono hxB).trans (Nat.floor_le_ceil B)
  have hlow := (le_div_iff₀ hp).mp (Nat.floor_le hx0)
  have hhigh := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one x)
  refine ⟨⟨i,by omega⟩,?_,?_⟩
  · exact (le_max_right 0 L).trans hhigh.le
  · have h1 : C*((i:ℝ)+4)*p ≤ 4*C*(p+max 0 L) := by
      have h2 : 0≤(i:ℝ)*p := by positivity
      change (i:ℝ)*p≤max 0 L at hlow
      nlinarith only [mul_le_mul_of_nonneg_left hlow hC.le,
        mul_nonneg hC.le h2]
    exact h1.trans_lt hq

/-- The union over a finite number of stopped likelihood slices costs
only the number of layers, absorbed in one confidence exponent. -/
theorem frame_layer_union {N : ℕ} {K : Pos→Pos} (hK : General.FlowKernel K)
    {T pad Cf cf : ℝ} {f : ℝ→Phase→ℝ} (hf : ChaosData T pad Cf cf f)
    (hN : 1≤N) {t : ℝ} (ht : t∈Icc 0 T)
    {B p C : ℝ} (hB : 0<B) (hp : 0<p) (hC : 0<C)
    (hcount : ((⌈B⌉₊+1:ℕ):ℝ)≤Real.exp p) (Q : Config N→ℝ)
    (htail : ∀ i : Fin (⌈B⌉₊+1), productLaw f t N {Z | C*((i.val:ℝ)+4)*p< |Q Z| }≤
      ENNReal.ofReal (Real.exp (-((i.val:ℝ)+4)*p))) :
    productLaw f 0 N {Z | General.likelihood K f t Z≤B*p ∧
        4*C*(p+max 0 (General.likelihood K f t Z))< |Q (General.flow K t Z)| }≤
      ENNReal.ofReal (Real.exp (-2*p)) := by
  let A (i : Fin (⌈B⌉₊+1)) : Set (Config N) := {Z | C*((i.val:ℝ)+4)*p< |Q Z| }
  let S (i : Fin (⌈B⌉₊+1)) : Set (Config N) :=
    {Z | General.likelihood K f t Z≤((i.val:ℝ)+1)*p ∧ General.flow K t Z∈A i}
  have hs (i : Fin (⌈B⌉₊+1)) : productLaw f 0 N (S i)≤ENNReal.ofReal (Real.exp (-3*p)) := by
    have h := frame_slice_transfer hK hf hN ht (H:=((i.val:ℝ)+1)*p) (A i)
    calc _ ≤ _ := h
      _ ≤ ENNReal.ofReal (Real.exp (((i.val:ℝ)+1)*p)) *
        ENNReal.ofReal (Real.exp (-((i.val:ℝ)+4)*p)) :=
        by gcongr; exact htail i
      _ = _ := by rw [←ENNReal.ofReal_mul (Real.exp_pos _).le,←Real.exp_add]; congr 2; ring
  have hsub : {Z | General.likelihood K f t Z≤B*p ∧
         4*C*(p+max 0 (General.likelihood K f t Z))< |Q (General.flow K t Z)| }⊆⋃ i,S i := by
    intro Z hZ
    obtain ⟨i,hi,hj⟩ := frame_layer_index hB hp hC hZ.1 hZ.2
    exact mem_iUnion.mpr ⟨i,hi,hj⟩
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_iUnion_fintype_le _ S
    _ ≤ ∑ _i : Fin (⌈B⌉₊+1), ENNReal.ofReal (Real.exp (-3*p)) :=
      Finset.sum_le_sum (fun i _=>hs i)
    _ = ENNReal.ofReal ((((⌈B⌉₊+1:ℕ):ℝ))*Real.exp (-3*p)) := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (calc
      _ ≤ Real.exp p*Real.exp (-3*p) := mul_le_mul_of_nonneg_right hcount (Real.exp_pos _).le
      _ = _ := by rw [←Real.exp_add]; congr 1; ring)

end ChaosF.Proofs

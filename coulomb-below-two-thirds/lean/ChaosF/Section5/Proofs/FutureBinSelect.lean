module
public import ChaosF.Section5.Proofs.FutureInternalFamily
public import ChaosF.Section5.Proofs.FuturePriceSym

@[expose] public section
namespace ChaosF.Proofs
open Set Finset

/-- The selected bin has a speed cap at least twice the actual
price speed (for transport to the endpoint) and at most four times
that speed. -/
theorem future_bin_select {N K : ℕ} (hN : 2≤N)
    (hCover : ∀ x : ℝ,(N:ℝ)⁻¹≤x → x≤4*logScale N^2 →
      ∃ k<K,x≤futureBinY N k ∧ futureBinY N k≤2*x)
    (y u : ℝ) (hy : (N:ℝ)⁻¹≤y) (hyh : y≤scH N)
    (hu : (N:ℝ)⁻¹≤u) (huV : u≤4*logScale N^2) (hyu : y≤scH N*u) :
    ∃ k l : Fin K,
      y≤futureBinY N k ∧ futureBinY N k≤2*y ∧ 2*u≤futureBinU N l ∧ futureBinU N l≤4*u ∧
      futureBinU N l≤20*logScale N^2 ∧ futureBinY N k≤scH N*futureBinU N l := by
  obtain ⟨hh,_,_,_,_,_,_,hh1,_,_,_,_,_⟩ := future_step_scales N hN
  have hlog := mid_logScale_one_le N hN
  have hyV : y≤4*logScale N^2 := hyh.trans (hh1.trans (by nlinarith))
  obtain ⟨k,hk,hY1,hY2⟩ := hCover y hy hyV
  obtain ⟨l,hl,hU1,hU2⟩ := hCover u hu huV
  refine ⟨⟨k,hk⟩,⟨l,hl⟩,hY1,hY2,?_,?_,?_,?_⟩
  · unfold futureBinU; linarith
  · unfold futureBinU; linarith
  · unfold futureBinU; nlinarith only [hU2,huV,sq_nonneg (logScale N)]
  · unfold futureBinU
    have hx := mul_le_mul_of_nonneg_left hU1 hh.le
    linarith only [hx,hY2,hyu]
end ChaosF.Proofs

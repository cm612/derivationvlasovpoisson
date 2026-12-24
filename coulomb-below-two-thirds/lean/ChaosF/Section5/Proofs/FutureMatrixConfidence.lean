module
public import ChaosF.Section5.Proofs.FutureMatrixUniformData
public import ChaosF.Section5.Proofs.FutureMatrixScaleAssembly
public import ChaosF.Section5.Proofs.FutureActualMatrix

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Filter
open scoped ENNReal

/-- Choose disjoint-tuple confidence with enough slack for one further
row-omission event. -/
theorem future_matrix_confidence (N : ℕ) (hN : 2≤N) (a : ℝ) (ha : 0<a) :
    ∃ n : ℕ,1≤n ∧ (a+2)*likelihoodScale N≤(n:ℝ) ∧ (n:ℝ)≤(a+3)*likelihoodScale N ∧
      2*ENNReal.ofReal (Real.exp (-(n:ℝ)))+ENNReal.ofReal (Real.exp (-(a+2)*likelihoodScale N))≤
        ENNReal.ofReal (Real.exp (-a*likelihoodScale N)) := by
  let p := likelihoodScale N
  have hp : 1≤p := Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
  let n := ⌈(a+2)*p⌉₊
  have hnp : (a+2)*p≤(n:ℝ) := Nat.le_ceil _
  have hnl : (n:ℝ)≤(a+3)*p := by
    have h := Nat.ceil_lt_add_one (show 0≤(a+2)*p by positivity)
    dsimp only [n]; linarith
  have hn : 1≤n := by
    by_contra! h
    have he : n=0 := by omega
    rw [he,Nat.cast_zero] at hnp
    nlinarith only [hnp,hp,ha,mul_nonneg ha.le (sub_nonneg.mpr hp)]
  refine ⟨n,hn,hnp,hnl,?_⟩
  have he : Real.exp (-(n:ℝ))≤Real.exp (-(a+2)*p) := Real.exp_le_exp.mpr (by linarith)
  have he' : 3*Real.exp (-(a+2)*p)≤Real.exp (-a*p) := by
    have h2 : (3:ℝ)≤Real.exp (2*p) := by linarith [Real.add_one_le_exp (2*p)]
    rw [show -(a+2)*p= -a*p + -(2*p) by ring,Real.exp_add,Real.exp_neg]
    calc
      _ = (3/Real.exp (2*p))*Real.exp (-a*p) := by ring
      _ ≤ _ := mul_le_of_le_one_left (Real.exp_nonneg _) ((div_le_one (Real.exp_pos _)).2 h2)
  calc
    _ ≤ 2*ENNReal.ofReal (Real.exp (-(a+2)*p))+ENNReal.ofReal (Real.exp (-(a+2)*p)) := by gcongr
    _ = ENNReal.ofReal (3*Real.exp (-(a+2)*p)) := by rw [show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),← ENNReal.ofReal_add (by positivity) (Real.exp_nonneg _)]; congr 1; ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal he'
end ChaosF.Proofs

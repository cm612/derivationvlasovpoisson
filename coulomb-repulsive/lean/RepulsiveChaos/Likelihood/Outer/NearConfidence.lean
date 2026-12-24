module
public import RepulsiveChaos.Likelihood.Outer.NearScales

/-! A06: deterministic conversion of logarithmic factors and of the finite
union of row/tuple tests into the prescribed exponential confidence. -/

@[expose] public section
namespace RepulsiveChaos
open Filter Topology

theorem outer_log_absorb_constant (A γ : ℝ) (hA : 0 < A) (hγ : 0 < γ) (k : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 1 ≤ N →
      A * logScale N^k * (N:ℝ)^(-γ) ≤ (N:ℝ)^(-γ/2) := by
  obtain ⟨C,hC,hlog⟩ := log_power_small k (γ/4) (by positivity)
  have hh : Tendsto (fun N : ℕ => (N:ℝ)^(γ/4)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < γ/4)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (hh.eventually_ge_atTop (A*C))
  refine ⟨N₀,?_⟩
  intro N hN hN1
  have hn : (0:ℝ)<N := by positivity
  calc
    _ ≤ A*(C*(N:ℝ)^(γ/4))*(N:ℝ)^(-γ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hlog N hN1) hA.le) (by positivity)
    _ = (A*C)*((N:ℝ)^(γ/4)*(N:ℝ)^(-γ)) := by ring
    _ ≤ (N:ℝ)^(γ/4)*((N:ℝ)^(γ/4)*(N:ℝ)^(-γ)) :=
      mul_le_mul_of_nonneg_right (hN₀ N hN) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add hn,← Real.rpow_add hn]
      congr 1; ring

/-- A bounded number of finite-row tests and the two tuple tests, with a
single confidence parameter `s=(a+3)*p`, cost at most `exp(-a*p)`. -/
theorem outer_near_confidence (δ a : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (ha : 0 < a) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N →
      let p := likelihoodScale δ N
      let s := (a+3)*p
      let n := ⌈s⌉₊
      0 < s ∧ 1 ≤ n ∧ (n:ℝ) ≤ (a+4)*p ∧
      8*(N:ℝ)*Real.exp (-s)+2*Real.exp (-(n:ℝ)) ≤ Real.exp (-a*p) := by
  let θ := 1/6-δ/8
  have hθ : 0 < θ := by dsimp [θ]; linarith
  obtain ⟨C,hC,hlog⟩ := log_power_small 1 (θ/2) (by positivity)
  have hlim : Tendsto (fun N : ℕ => (N:ℝ)^(θ/2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < θ/2)).comp tendsto_natCast_atTop_atTop
  have hpLim : Tendsto (likelihoodScale δ) atTop atTop :=
    (tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop C)
  obtain ⟨N₂,hN₂⟩ := eventually_atTop.mp (hpLim.eventually_ge_atTop 10)
  refine ⟨max N₁ N₂,?_⟩
  intro N hN hN2
  let p := likelihoodScale δ N
  let s := (a+3)*p
  let n := ⌈s⌉₊
  have hn : (0:ℝ)<N := by positivity
  have hn1 : 1 ≤ N := by omega
  have hp : 10 ≤ p := hN₂ N ((le_max_right _ _).trans hN)
  have hp1 : 1 ≤ p := by linarith
  have hs : 0 < s := by dsimp [s]; positivity
  have hn0 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hs).ne'
  have hnl : s ≤ (n:ℝ) := Nat.le_ceil s
  have hnu : (n:ℝ) ≤ s+1 := (Nat.ceil_lt_add_one hs.le).le
  have hℓ : logScale N ≤ p := by
    have h := hlog N hn1
    rw [pow_one] at h
    calc _ ≤ C*(N:ℝ)^(θ/2) := h
      _ ≤ (N:ℝ)^(θ/2)*(N:ℝ)^(θ/2) :=
        mul_le_mul_of_nonneg_right (hN₁ N ((le_max_left _ _).trans hN)) (by positivity)
      _ = p := by rw [← Real.rpow_add hn]; congr 1; ring
  have hln : Real.log (10*(N:ℝ)) ≤ 2*p := by
    rw [show 10*(N:ℝ) = 5*(2*(N:ℝ)) by ring,Real.log_mul (by norm_num) (by positivity)]
    have h5 := Real.log_le_sub_one_of_pos (show (0:ℝ)<5 by norm_num)
    change Real.log 5+logScale N ≤ _
    linarith
  have he : 10*(N:ℝ) ≤ Real.exp (2*p) := by
    rw [← Real.exp_log (show 0<10*(N:ℝ) by positivity)]
    exact Real.exp_le_exp.mpr hln
  refine ⟨hs,hn0,?_,?_⟩
  · dsimp [s] at hnu; nlinarith
  · have hEn := Real.exp_le_exp.mpr (neg_le_neg hnl)
    calc
      _ ≤ 8*(N:ℝ)*Real.exp (-s)+2*Real.exp (-s) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hEn (by norm_num))
      _ ≤ (10*(N:ℝ))*Real.exp (-s) := by
        have hNr : (1:ℝ) ≤ N := by exact_mod_cast hn1
        have he := mul_le_mul_of_nonneg_right (show (2:ℝ)≤2*N by linarith) (Real.exp_pos (-s)).le
        linarith
      _ ≤ Real.exp (2*p)*Real.exp (-s) := mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
      _ = Real.exp (2*p-s) := by rw [← Real.exp_add,sub_eq_add_neg]
      _ ≤ Real.exp (-a*p) := Real.exp_le_exp.mpr (by dsimp [s]; nlinarith)

end RepulsiveChaos

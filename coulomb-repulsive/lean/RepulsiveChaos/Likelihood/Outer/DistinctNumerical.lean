module
public import RepulsiveChaos.Likelihood.Outer.NearConfidence
public import RepulsiveChaos.Likelihood.Outer.DistinctScales

/-! A07: the source discrepancy, Gram row, fresh-mark cap and
conditional variance have the strict polynomial gaps of the manuscript. -/

@[expose] public section
namespace RepulsiveChaos
open Filter Topology

theorem outer_a07_numerical (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    {N : ℕ} (hN : 2 ≤ N) {L A k : ℝ} (hL : 0 ≤ L) (hA : 0 ≤ A) (hk : 0 ≤ k) :
    let p := likelihoodScale δ N
    let q := charge N
    let τ := avgTau δ N
    let R := radiusR δ N
    let y := (scatterS δ N)^2
    let M := coreM δ N
    let s := k*p
    let bG := L*q*τ/R^2
    let mG := L*q*τ^2
    let bΓ := (N:ℝ)*bG*mG
    let mΓ := (N:ℝ)*mG^2
    let Cs := Real.sqrt 3*(Real.sqrt (2*A*k)+2/3*A*k)+A
    let D := Cs*p/M
    let K := (2*k+3)*L^2*τ^4
    let G := 2*(k+1)*L*τ^2
    (Real.sqrt 3*(Real.sqrt (2*((N:ℝ)*(A*q^2/y))*s)+2/3*(A*q/y^2)*s)+A*y ≤ D) ∧
    (2*((N:ℝ)*mΓ+s*bΓ)+bΓ ≤ K) ∧
    (2*((N:ℝ)*mG+s*bG) ≤ G) ∧
    (D^2*((N:ℝ)*K) ≤ Cs^2*(2*k+3)*L^2*p*(N:ℝ)^(-(1/10:ℝ))) ∧
    (D*G ≤ 2*Cs*(k+1)*L*(N:ℝ)^(-(1/10:ℝ))) := by
  dsimp only
  let p := likelihoodScale δ N
  let q := charge N
  let τ := avgTau δ N
  let R := radiusR δ N
  let y := (scatterS δ N)^2
  let M := coreM δ N
  let s := k*p
  let bG := L*q*τ/R^2
  let mG := L*q*τ^2
  let bΓ := (N:ℝ)*bG*mG
  let mΓ := (N:ℝ)*mG^2
  let Cs := Real.sqrt 3*(Real.sqrt (2*A*k)+2/3*A*k)+A
  let D := Cs*p/M
  let K := (2*k+3)*L^2*τ^4
  let G := 2*(k+1)*L*τ^2
  obtain ⟨hqy,hεy,hqy2,hqy1,hyM,hsqrt,hvar,hcap⟩ := outer_a07_scales δ hδ hδ' hN
  obtain ⟨hp1,hpM,hyτ,hy1,hp2M,hpg,hyE,hs1,hs2,hτR,hgain⟩ := outer_a06_scales δ hδ hδ' hN
  have hn : (0:ℝ)<N := by positivity
  have hq : 0 < q := inv_pos.mpr hn
  have hp : 0 < p := Real.rpow_pos_of_pos hn _
  have hτ : 0 < τ := Real.rpow_pos_of_pos hn _
  have hR : 0 < R := Real.rpow_pos_of_pos hn _
  have hy : 0 < y := sq_pos_of_pos (Real.sqrt_pos.2 (div_pos hq (coreRadius_pos (by omega : 1 ≤ N) δ)))
  have hM : 0 < M := div_pos hq (sq_pos_of_pos (coreRadius_pos (by omega : 1 ≤ N) δ))
  have hNq : (N:ℝ)*q = 1 := mul_inv_cancel₀ hn.ne'
  have hCs : 0 ≤ Cs := by dsimp [Cs]; positivity
  have he : q/y^2 = 1/M := hqy2
  have h1 : p*q*τ/R^2 ≤ τ^2 := (div_le_iff₀ (by positivity : 0<R^2)).2 hpg
  have hΓ : bΓ = L^2*(q*τ^3/R^2) := by
    dsimp [bΓ,bG,mG]
    calc _ = ((N:ℝ)*q)*(L^2*(q*τ^3/R^2)) := by ring
      _ = _ := by rw [hNq,one_mul]
  have hmΓ : (N:ℝ)*mΓ = L^2*τ^4 := by
    dsimp [mΓ,mG]
    calc _ = ((N:ℝ)*q)^2*(L^2*τ^4) := by ring
      _ = _ := by rw [hNq]; ring
  have hΓp : p*bΓ ≤ L^2*τ^4 := by
    rw [hΓ]
    calc _ = L^2*τ^2*(p*q*τ/R^2) := by ring
      _ ≤ L^2*τ^2*τ^2 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have hΓ0 : 0 ≤ bΓ := by dsimp [bΓ,bG,mG]; positivity
  have hΓ1 : bΓ ≤ L^2*τ^4 := (le_mul_of_one_le_left hΓ0 hp1).trans hΓp
  refine ⟨?_,?_,?_,?_,?_⟩
  · have he1 : 2*((N:ℝ)*(A*q^2/y))*s = (2*A*k)*(p*(coreRadius δ N)) := by
      dsimp [s]
      calc _ = ((N:ℝ)*q)*(2*A*k)*(p*(q/y)) := by ring
        _ = _ := by rw [hNq,one_mul,hqy1]
    rw [he1,Real.sqrt_mul (by positivity : 0 ≤ 2*A*k)]
    have he2 : 2/3*(A*q/y^2)*s = (2/3*A*k)*(p/M) := by
      calc _ = (2/3*A*k)*p*(q/y^2) := by dsimp [s]; ring
        _ = _ := by rw [he]; ring
    rw [he2]
    calc
      _ ≤ Real.sqrt 3*(Real.sqrt (2*A*k)*(p/M)+(2/3*A*k)*(p/M))+A*(p/M) :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _)) le_rfl) (Real.sqrt_nonneg _))
          (mul_le_mul_of_nonneg_left hyM hA)
      _ = D := by dsimp [D,Cs]; ring
  · rw [hmΓ]
    have hsΓ : s*bΓ ≤ k*(L^2*τ^4) := by
      dsimp [s]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hΓp hk
    calc
      _ ≤ 2*(L^2*τ^4+k*(L^2*τ^4))+L^2*τ^4 :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsΓ) (by norm_num)) hΓ1
      _ = K := by dsimp [K]; ring
  · have hmG : (N:ℝ)*mG=L*τ^2 := by
      dsimp [mG]; calc _ = (N:ℝ)*q*(L*τ^2) := by ring
                        _ = _ := by rw [hNq,one_mul]
    have hsG : s*bG ≤ k*L*τ^2 := by
      dsimp [s,bG]
      calc _ = k*L*(p*q*τ/R^2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [hmG]
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsG) (by norm_num)).trans_eq (by ring)
  · calc
      D^2*((N:ℝ)*K) = Cs^2*(2*k+3)*L^2*p*((N:ℝ)*p*τ^4/M^2) := by dsimp [D,K]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hvar (by positivity)
  · calc
      D*G = 2*Cs*(k+1)*L*(p*τ^2/M) := by dsimp [D,G]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcap (by positivity)

/-- The exceptional fraction of colours is allowed to be polynomially
small, while the fixed-fibre tests have a stronger stretched exponential. -/
theorem outer_distinct_confidence (δ a ζ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (ha : 0 < a) (hζ : 0 < ζ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N →
      let p := likelihoodScale δ N
      let s := (a+3)*p
      let η := (N:ℝ)^(-(10:ℝ))
      Real.exp (-((N:ℝ)^(1/6-δ/8+ζ))) ≤ Real.exp (-s) ∧
      (7*(N:ℝ)+1)*Real.exp (-s)/η+(N:ℝ)*Real.exp (-s) ≤ Real.exp (-a*p) := by
  let θ := (1/6-δ/8:ℝ)
  have hθ : 0 < θ := by dsimp [θ]; linarith
  obtain ⟨C,hC,hlog⟩ := log_power_small 1 (θ/2) (by positivity)
  have hlim : Tendsto (fun N : ℕ => (N:ℝ)^(θ/2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < θ/2)).comp tendsto_natCast_atTop_atTop
  have hζlim : Tendsto (fun N : ℕ => (N:ℝ)^ζ) atTop atTop :=
    (tendsto_rpow_atTop hζ).comp tendsto_natCast_atTop_atTop
  have hpLim : Tendsto (likelihoodScale δ) atTop atTop :=
    (tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop (11*C))
  obtain ⟨N₂,hN₂⟩ := eventually_atTop.mp (hpLim.eventually_ge_atTop 10)
  obtain ⟨N₃,hN₃⟩ := eventually_atTop.mp (hζlim.eventually_ge_atTop (a+3))
  refine ⟨max N₁ (max N₂ N₃),?_⟩
  intro N hN hN2
  have hn : (0:ℝ)<N := by positivity
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1 ≤ N by omega)
  let p := likelihoodScale δ N
  let s := (a+3)*p
  let η := (N:ℝ)^(-(10:ℝ))
  have hp : 10 ≤ p := hN₂ N ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  have hpn : 0 ≤ p := by linarith
  have hζN := hN₃ N ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hℓ : 11*logScale N ≤ p := by
    have h := hlog N (show 1≤N by omega)
    rw [pow_one] at h
    calc _ ≤ (11*C)*(N:ℝ)^(θ/2) := by linarith only [(mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤11))]
      _ ≤ (N:ℝ)^(θ/2)*(N:ℝ)^(θ/2) := mul_le_mul_of_nonneg_right
        (hN₁ N ((le_max_left _ _).trans hN)) (by positivity)
      _ = p := by rw [← Real.rpow_add hn]; congr 1; ring
  refine ⟨?_,?_⟩
  · apply Real.exp_le_exp.mpr
    rw [Real.rpow_add hn]
    exact neg_le_neg ((le_of_eq (mul_comm _ _)).trans (mul_le_mul_of_nonneg_left hζN hpn))
  · have hη : 0 < η := Real.rpow_pos_of_pos hn _
    have hη1 : η ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
    have he : (1/η) = (N:ℝ)^10 := by
      dsimp [η]; rw [Real.rpow_neg hn.le,one_div,inv_inv]; norm_num
    have hlogN : Real.log N ≤ logScale N := by
      unfold logScale; exact Real.log_le_log hn (by linarith)
    have hln : Real.log (9*(N:ℝ)^11) ≤ 2*p := by
      rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
      have h9 := Real.log_le_sub_one_of_pos (show (0:ℝ)<9 by norm_num)
      norm_num at h9 ⊢
      linarith
    have he2 : 9*(N:ℝ)^11 ≤ Real.exp (2*p) := by
      rw [← Real.exp_log (show 0<9*(N:ℝ)^11 by positivity)]
      exact Real.exp_le_exp.mpr hln
    calc
      _ ≤ (9*(N:ℝ)*Real.exp (-s))/η := by
        have h1 : (N:ℝ)*Real.exp (-s) ≤ (N:ℝ)*Real.exp (-s)/η :=
          (le_div_iff₀ hη).2 (mul_le_of_le_one_right (by positivity) hη1)
        have h2 : 7*(N:ℝ)+1 ≤ 8*N := by linarith
        calc _ ≤ (8*(N:ℝ)*Real.exp (-s))/η+(N:ℝ)*Real.exp (-s)/η :=
                add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) hη.le) h1
          _ = _ := by ring
      _ = (9*(N:ℝ)^11)*Real.exp (-s) := by
        calc _ = 9*(N:ℝ)*Real.exp (-s)*(1/η) := by ring
          _ = _ := by rw [he]; ring
      _ ≤ Real.exp (2*p)*Real.exp (-s) := mul_le_mul_of_nonneg_right he2 (by positivity)
      _ = Real.exp (2*p-s) := by rw [← Real.exp_add,sub_eq_add_neg]
      _ ≤ Real.exp (-a*p) := Real.exp_le_exp.mpr (by dsimp [s]; nlinarith)

/-- A crude deterministic colour cap, sufficient on the polynomially
small bad fraction. -/
theorem outer_a07_cap (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    {N : ℕ} (hN : 2 ≤ N) {L A : ℝ} (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hLA : L*A ≤ N) :
    let q := charge N
    let τ := avgTau δ N
    let R := radiusR δ N
    let y := (scatterS δ N)^2
    (N:ℝ)^3*(L*q*τ/R^2)*(A*q/y^2) ≤ (N:ℝ)^5 := by
  dsimp only
  let p := likelihoodScale δ N
  let q := charge N
  let τ := avgTau δ N
  let R := radiusR δ N
  let M := coreM δ N
  let y := (scatterS δ N)^2
  have hn : (0:ℝ)<N := by positivity
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : 0 < p := Real.rpow_pos_of_pos hn _
  have hτ : 0 < τ := Real.rpow_pos_of_pos hn _
  have hR : 0 < R := Real.rpow_pos_of_pos hn _
  have hq : 0 < q := inv_pos.mpr hn
  have hM : 0 < M := div_pos hq (sq_pos_of_pos (coreRadius_pos (by omega : 1 ≤ N) δ))
  obtain ⟨hp1,hpM,hyτ,hy1,hp2M,hpg,hye,hs1,hs2,hτR,hgain⟩ := outer_a06_scales δ hδ hδ' hN
  have hτ1 : τ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  have h1 : p*q*τ/R^2 ≤ τ^2 := (div_le_iff₀ (by positivity)).2 hpg
  have hB : L*q*τ/R^2 ≤ L := by
    have h' : q*τ/R^2 ≤ 1 := by
      calc
        _ ≤ p*(q*τ/R^2) := le_mul_of_one_le_left (by positivity) hp1
        _ = p*q*τ/R^2 := by ring
        _ ≤ τ^2 := h1
        _ ≤ _ := by nlinarith
    calc
      _ = L*(q*τ/R^2) := by ring
      _ ≤ _ := mul_le_of_le_one_right hL h'
  have hU : A*q/y^2 ≤ A*p := by
    have he := (outer_a07_scales δ hδ hδ' hN).2.2.1
    calc
      _ = A*(q/y^2) := by ring
      _ = A*(1/M) := by rw [he]
      _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hM).2 hpM) hA
  have hpN : p ≤ N := by
    calc p ≤ (N:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      _ = _ := Real.rpow_one _
  have hU0 : 0 ≤ A*q/y^2 := by positivity
  change (N:ℝ)^3*(L*q*τ/R^2)*(A*q/y^2) ≤ _
  calc
    _ ≤ (N:ℝ)^3*L*(A*p) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hB (by positivity)) hU hU0 (by positivity)
    _ = (N:ℝ)^3*(L*A)*p := by ring
    _ ≤ (N:ℝ)^3*(N:ℝ)*(N:ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hLA (by positivity)) hpN hp.le (by positivity)
    _ = _ := by ring

theorem outer_log_absorb_cap {A : ℝ} {N : ℕ} (hN : 0 < N) (k : ℕ)
    (h : A*logScale N^k*(N:ℝ)^(-2:ℝ) ≤ (N:ℝ)^(-2/2:ℝ)) :
    A*logScale N^k ≤ N := by
  have hn : (0:ℝ)<N := by positivity
  calc
    _ = (A*logScale N^k*(N:ℝ)^(-2:ℝ))*(N:ℝ)^2 := by
      rw [Real.rpow_neg hn.le,show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast]; field_simp
    _ ≤ (N:ℝ)^(-2/2:ℝ)*(N:ℝ)^2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = _ := by rw [show (-2/2:ℝ)=(-1:ℝ) by norm_num,Real.rpow_neg_one]; field_simp


end RepulsiveChaos

module
public import RepulsiveChaos.Likelihood.Outer.NearScales

/-! A06's explicit combination of the Bernstein thresholds and the pair
counts with the deterministic algebra. -/

@[expose] public section
namespace RepulsiveChaos

theorem outer_a06_numerical (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    {N : ℕ} (hN : 2 ≤ N) {L A k : ℝ} (hL : 0 ≤ L) (hA : 0 ≤ A) (hk : 0 ≤ k)
    (n : ℕ) (hn : (n:ℝ) ≤ (k+1)*likelihoodScale δ N) :
    let p := likelihoodScale δ N
    let q := charge N
    let τ := avgTau δ N
    let R := radiusR δ N
    let ε := coreRadius δ N
    let y := (scatterS δ N)^2
    let M := coreM δ N
    let s := k*p
    let mG := L*q*τ^2
    let bG := L*q*τ/R^2
    let gRow := 2*((N:ℝ)*mG+s*bG)
    let gSigned := Real.sqrt 3*(Real.sqrt (2*((N:ℝ)*(bG*mG))*s)+2/3*bG*s)
    let dRow := 2*((N:ℝ)*(A*q)+s*(A*M))
    let dNear := 2*Real.exp 1*((N:ℝ)^2*(A*q*y))+4*(n:ℝ)*(2*dRow)
    let dMid := 2*Real.exp 1*((N:ℝ)^2*(A*q*τ))+4*(n:ℝ)*(2*dRow)
    let dFar := A*q/τ^2
    gSigned*dNear+bG*dMid+dFar*((N:ℝ)*gRow) ≤
      (L*A*( (Real.sqrt 3*(Real.sqrt (2*k)+2/3*k)+1)*
        (2*Real.exp 1+16*(k+1)^2)+2*(k+1))) * p*(N:ℝ)^(-δ/4) := by
  dsimp only
  let p := likelihoodScale δ N
  let q := charge N
  let τ := avgTau δ N
  let R := radiusR δ N
  let ε := coreRadius δ N
  let y := (scatterS δ N)^2
  let M := coreM δ N
  let s := k*p
  let mG := L*q*τ^2
  let bG := L*q*τ/R^2
  let gRow := 2*((N:ℝ)*mG+s*bG)
  let gSigned := Real.sqrt 3*(Real.sqrt (2*((N:ℝ)*(bG*mG))*s)+2/3*bG*s)
  let dRow := 2*((N:ℝ)*(A*q)+s*(A*M))
  let dNear := 2*Real.exp 1*((N:ℝ)^2*(A*q*y))+4*(n:ℝ)*(2*dRow)
  let dMid := 2*Real.exp 1*((N:ℝ)^2*(A*q*τ))+4*(n:ℝ)*(2*dRow)
  let dFar := A*q/τ^2
  let gain := (N:ℝ)^(-δ/4)
  let Cs := Real.sqrt 3*(Real.sqrt (2*k)+2/3*k)
  let Ct := 2*Real.exp 1+16*(k+1)^2
  change gSigned*dNear+bG*dMid+dFar*((N:ℝ)*gRow) ≤
    L*A*((Cs+1)*Ct+2*(k+1))*p*gain
  obtain ⟨hp1,hpM,hyτ,hy1,hp2M,hpg,hye,hsg,hg2,hτR,hgain⟩ :=
    outer_a06_scales δ hδ hδ' hN
  have hNpos : (0:ℝ)<N := by positivity
  have hq : 0 < q := inv_pos.mpr hNpos
  have hp : 0 < p := zero_lt_one.trans_le hp1
  have hτ : 0 < τ := Real.rpow_pos_of_pos hNpos _
  have hR : 0 < R := Real.rpow_pos_of_pos hNpos _
  have hε : 0 < ε := Real.rpow_pos_of_pos hNpos _
  have hy : 0 ≤ y := sq_nonneg _
  have hM : 0 ≤ M := by dsimp [M,coreM]; positivity
  have hNq : (N:ℝ)*q = 1 := mul_inv_cancel₀ hNpos.ne'
  have hCs : 0 ≤ Cs := by dsimp [Cs]; positivity
  have hCt : 0 ≤ Ct := by dsimp [Ct]; positivity
  have hgain0 : 0 ≤ gain := Real.rpow_nonneg hNpos.le _
  have hGcap : 0 ≤ bG := by dsimp [bG]; positivity
  have hDrow : 0 ≤ dRow := by dsimp [dRow,s]; positivity
  have hgRow : gRow ≤ 2*L*(k+1)*τ^2 := by
    have h1 : p*q*τ/R^2 ≤ τ^2 := (div_le_iff₀ (by positivity : 0<R^2)).2 hpg
    calc
      gRow = 2*(L*τ^2+k*L*(p*q*τ/R^2)) := by
        dsimp [gRow,mG,bG,s]
        calc _ = 2*((N:ℝ)*q*L*τ^2+k*L*(p*q*τ/R^2)) := by ring
          _ = _ := by rw [hNq,one_mul]
      _ ≤ 2*(L*τ^2+k*L*τ^2) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 (by positivity))) (by norm_num)
      _ = _ := by ring
  have hgSigned : gSigned ≤ L*Cs*p*ε*gain := by
    have hs : 2*((N:ℝ)*(bG*mG))*s = L^2*((2*k)*(p*q*τ^3/R^2)) := by
      dsimp [bG,mG,s]
      calc _ = ((N:ℝ)*q)*(L^2*((2*k)*(p*q*τ^3/R^2))) := by ring
        _ = _ := by rw [hNq,one_mul]
    have h2 : Real.sqrt (2*((N:ℝ)*(bG*mG))*s) =
        L*Real.sqrt (2*k)*Real.sqrt (p*q*τ^3/R^2) := by
      rw [hs,Real.sqrt_mul (sq_nonneg L),Real.sqrt_sq hL,Real.sqrt_mul (by positivity : 0≤2*k)]
      ring
    dsimp [gSigned]
    rw [h2]
    calc
      _ = Real.sqrt 3*(L*Real.sqrt (2*k)*Real.sqrt (p*q*τ^3/R^2) +
          (2/3*k*L)*(p*q*τ/R^2)) := by dsimp [bG,s]; ring
      _ ≤ Real.sqrt 3*(L*Real.sqrt (2*k)*(p*ε*gain)+(2/3*k*L)*(p*ε*gain)) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left hsg (by positivity))
          (mul_le_mul_of_nonneg_left hg2 (by positivity))) (Real.sqrt_nonneg _)
      _ = _ := by dsimp [Cs]; ring
  have hdRow : dRow ≤ 2*A*(k+1)*p*M := by
    calc
      dRow = 2*(A+k*p*(A*M)) := by dsimp [dRow,s]; rw [show (N:ℝ)*(A*q) = A*((N:ℝ)*q) by ring,hNq,mul_one]
      _ ≤ 2*(A*(p*M)+k*p*(A*M)) :=
        mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_right hA hpM) le_rfl) (by norm_num)
      _ = _ := by ring
  have hdBound (r : ℝ) (hr : 0 ≤ r) (hyr : y ≤ r) :
      2*Real.exp 1*((N:ℝ)^2*(A*q*r))+4*(n:ℝ)*(2*dRow) ≤ A*Ct*(N:ℝ)*r := by
    have hpM' : p^2*M ≤ (N:ℝ)*r := hp2M.trans (mul_le_mul_of_nonneg_left hyr hNpos.le)
    have hh : 4*(n:ℝ)*(2*dRow) ≤ 16*A*(k+1)^2*(p^2*M) := by
      calc
        _ ≤ 4*((k+1)*p)*(2*(2*A*(k+1)*p*M)) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hn (by norm_num))
            (mul_le_mul_of_nonneg_left hdRow (by norm_num)) (by positivity) (by positivity)
        _ = _ := by ring
    have hh' : 4*(n:ℝ)*(2*dRow) ≤ 16*A*(k+1)^2*((N:ℝ)*r) :=
      hh.trans (mul_le_mul_of_nonneg_left hpM' (by positivity))
    calc
      _ ≤ 2*Real.exp 1*((N:ℝ)^2*(A*q*r))+16*A*(k+1)^2*((N:ℝ)*r) := add_le_add le_rfl hh'
      _ = A*Ct*(N:ℝ)*r := by
        dsimp [Ct]
        calc _ = 2*Real.exp 1*(((N:ℝ)*q)*A*(N:ℝ)*r)+16*A*(k+1)^2*((N:ℝ)*r) := by ring
          _ = _ := by rw [hNq,one_mul]; ring
  have hdNear : dNear ≤ A*Ct*(N:ℝ)*y := hdBound y hy le_rfl
  have hdMid : dMid ≤ A*Ct*(N:ℝ)*τ := hdBound τ hτ.le hyτ
  have hAnear : gSigned*dNear ≤ L*Cs*A*Ct*p*gain := by
    have hdn0 : 0 ≤ dNear := by dsimp [dNear]; positivity
    have hs0 : 0 ≤ L*Cs*p*ε*gain := by positivity
    calc _ ≤ (L*Cs*p*ε*gain)*(A*Ct*(N:ℝ)*y) := mul_le_mul hgSigned hdNear hdn0 hs0
      _ = L*Cs*A*Ct*p*gain := by
        calc _ = L*Cs*A*Ct*p*gain*(ε*((N:ℝ)*y)) := by ring
          _ = _ := by
            rw [hye,show coreRadius δ N = ε from rfl]
            field_simp
  have hAmid : bG*dMid ≤ L*A*Ct*p*gain := by
    calc
      _ ≤ bG*(A*Ct*(N:ℝ)*τ) := mul_le_mul_of_nonneg_left hdMid hGcap
      _ = L*A*Ct*(τ^2/R^2) := by
        dsimp [bG]
        calc _ = ((N:ℝ)*q)*L*A*Ct*(τ^2/R^2) := by ring
          _ = _ := by rw [hNq,one_mul]
      _ ≤ L*A*Ct*(p*gain) := mul_le_mul_of_nonneg_left hτR (show 0 ≤ L*A*Ct by positivity)
      _ = _ := by ring
  have hAfar : dFar*((N:ℝ)*gRow) ≤ 2*A*L*(k+1)*p*gain := by
    calc
      _ ≤ dFar*((N:ℝ)*(2*L*(k+1)*τ^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgRow hNpos.le) (by dsimp [dFar]; positivity)
      _ = 2*A*L*(k+1) := by
        dsimp [dFar]
        calc
          _ = (N:ℝ)*q*(2*A*L*(k+1)) := by field_simp
          _ = _ := by rw [hNq,one_mul]
      _ ≤ (2*A*L*(k+1))*(p*gain) :=
        le_mul_of_one_le_right (show 0 ≤ 2*A*L*(k+1) by positivity) hgain
      _ = _ := by ring
  calc
    _ ≤ L*Cs*A*Ct*p*gain+L*A*Ct*p*gain+2*A*L*(k+1)*p*gain := add_le_add (add_le_add hAnear hAmid) hAfar
    _ = _ := by ring

end RepulsiveChaos

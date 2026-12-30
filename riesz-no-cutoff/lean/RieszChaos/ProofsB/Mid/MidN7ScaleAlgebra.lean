module
public import RieszChaos.ProofsB.Mid.MidResidualScalePositive
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
/-- A common arbitrary-loss envelope for the seven physical N7
columns. Squaring at the very end keeps the precise N powers. -/
theorem mid_N7_scale_algebra (sc : MidScales) (N : ℕ) (hN : 0<N)
    {d₀ Q J J' P G M R D D₂ C₀ C₁ C₂ C₃ C₄ CJ CIJ CIJK : ℝ}
    (hQ : 1 ≤ Q) (hc : 0 ≤ C₀ ∧ C₀ ≤ Q ∧ 0 ≤ C₁ ∧ C₁ ≤ Q ∧ 0 ≤ C₂ ∧ C₂ ≤ Q ∧ 0 ≤ C₃ ∧ C₃ ≤ Q ∧ 0 ≤ C₄ ∧ C₄ ≤ Q ∧ 0 ≤ CJ ∧ CJ ≤ Q ∧ 0 ≤ CIJ ∧ CIJ ≤ Q ∧ 0 ≤ CIJK ∧ CIJK ≤ Q)
    (hJ : 0 ≤ J) (hJQ : J ≤ Q) (hJ' : 0 ≤ J') (hJ'Q : J' ≤ Q)
    (hP : 0 ≤ P) (hG : 0 ≤ G) (hM : 0 ≤ M) (hR : 0 ≤ R) (hD : 0 ≤ D) (hD₂ : 0 ≤ D₂)
    (hPr : P ≤ Q*midM2 sc N) (hGr : G ≤ Q*midG sc N)
    (hMr : M ≤ Q*(sc.h N/sc.r N)*midM2 sc N) (hRr : R ≤ Q*(sc.h N/sc.r N)*midM1 sc N)
    (hDr : D ≤ Q*midD sc N) (hD₂r : D₂ ≤ Q*(sc.h N/sc.r N)*midD sc N)
    (hB : 0<sc.B N) (hL : 0<sc.L N) (hr : 0<sc.r N) (hh : 0<sc.h N) (he : 0<sc.e N)
    (hBd : sc.B N^d₀ ≤ Q*sc.B N^sc.d) (hed : sc.e N^(-(1:ℝ)/2+d₀) ≤ Q*midKappa sc N) :
    let b₀ := C₀*sc.e N^(-(1:ℝ)/2+d₀)*Real.sqrt (sc.L N)*J*sc.B N^d₀*P/(N:ℝ)
    let bi := Real.sqrt 2*(C₁*sc.e N^(-(1:ℝ)/2+d₀)*J'*sc.L N^2*sc.B N^d₀*G/(N:ℝ)+C₂*sc.e N^(-(1:ℝ)/2+d₀)*sc.L N*J^2*sc.B N^(2*d₀)*M/(N:ℝ)^2)
    let bk := C₃*sc.e N^(-(1:ℝ)/2+d₀)*sc.L N*J^2*sc.B N^(2*d₀)*M/(N:ℝ)^2
    let bik := C₄*sc.e N^(-(1:ℝ)/2+d₀)*sc.L N*J^2*sc.B N^(2*d₀)*R/(N:ℝ)^2
    let bj := CJ*sc.e N^(-(1:ℝ)/2+d₀)*Real.sqrt (sc.L N)*J*sc.B N^d₀*D/(N:ℝ)
    let bij := CIJ*sc.e N^(-(1:ℝ)/2+d₀)*sc.L N*J*sc.B N^(1+d₀)*D/(N:ℝ)
    let bijk := CIJK*sc.e N^(-(1:ℝ)/2+d₀)*sc.L N*J^2*sc.B N^(2*d₀)*D₂/(N:ℝ)^2
    192*(b₀^2+(N:ℝ)*(bi^2+bj^2+bk^2)+(N:ℝ)^2*(bij^2+bik^2+bij^2)+(N:ℝ)^3*bijk^2) ≤
      (Real.sqrt 1536 * (2*Q^7)*mid2Second sc N)^2 := by
  intro b₀ bi bk bik bj bij bijk
  obtain ⟨hC₀,hC₀Q,hC₁,hC₁Q,hC₂,hC₂Q,hC₃,hC₃Q,hC₄,hC₄Q,hCJ,hCJQ,hCIJ,hCIJQ,hCIJK,hCIJKQ⟩ := hc
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have hsN : 0<Real.sqrt (N:ℝ) := Real.sqrt_pos_of_pos hn
  have hQ0 : 0 ≤ Q := by linarith
  have hκ : 0 ≤ midKappa sc N := by unfold midKappa; positivity
  have hM1 : 0 ≤ midM1 sc N := by unfold midM1 midD; positivity
  have hM2 : 0 ≤ midM2 sc N := by unfold midM2 midG; positivity
  have hG0 : 0 ≤ midG sc N := by unfold midG; positivity
  have hD0 : 0 ≤ midD sc N := by unfold midD; positivity
  have hX0 : 0 ≤ midX sc N := by unfold midX midC2; positivity
  have hQ5 : Q^5 ≤ Q^7 := pow_le_pow_right₀ hQ (by norm_num)
  have hBd2 : sc.B N^(2*d₀) ≤ Q^2*sc.B N^(2*sc.d) := by
    rw [show 2*d₀=d₀+d₀ by ring,show 2*sc.d=sc.d+sc.d by ring,Real.rpow_add hB,Real.rpow_add hB]
    calc _ ≤ (Q*sc.B N^sc.d)*(Q*sc.B N^sc.d) := by gcongr
      _ = _ := by ring
  have hBd1 : sc.B N^(1+d₀) ≤ Q*sc.B N^(1+sc.d) := by
    rw [Real.rpow_add hB,Real.rpow_add hB,Real.rpow_one]
    calc _ ≤ sc.B N*(Q*sc.B N^sc.d) := by gcongr
      _ = _ := by ring
  have hX : midX sc N = sc.L N*sc.B N^(2*sc.d)*sc.h N/((N:ℝ)*sc.r N) := by
    unfold midX midC2
    rw [mul_pow,Real.sq_sqrt hL.le,←Real.rpow_natCast (sc.B N^sc.d) 2,←Real.rpow_mul hB.le]
    norm_num
    rw [mul_comm sc.d 2]
  let κ := midKappa sc N/(N:ℝ)
  let A₀ := κ*midC2 sc N*midM2 sc N
  let Ai := κ*Real.sqrt (N:ℝ)*(sc.L N^2*sc.B N^sc.d*midG sc N+midX sc N*midM2 sc N)
  let Ak := κ*Real.sqrt (N:ℝ)*midX sc N*midM2 sc N
  let Aj := κ*Real.sqrt (N:ℝ)*midC2 sc N*midD sc N
  let Aik := κ*(N:ℝ)*midX sc N*midM1 sc N
  let Aij := κ*(N:ℝ)*midC1 sc N*midD sc N
  let Aijk := κ*(N:ℝ)^((3:ℝ)/2)*midX sc N*midD sc N
  have hB0 : b₀ ≤ Q^7*A₀ := by
    unfold b₀ A₀ κ midC2
    calc _ ≤ Q*(Q*midKappa sc N)*Real.sqrt (sc.L N)*Q*(Q*sc.B N^sc.d)*(Q*midM2 sc N)/(N:ℝ) := by gcongr
      _ = Q^5*(midKappa sc N/(N:ℝ)* (Real.sqrt (sc.L N)*sc.B N^sc.d)*midM2 sc N) := by ring
      _ ≤ _ := by gcongr
  have hBi : Real.sqrt (N:ℝ)*bi ≤ 2*Q^7*Ai := by
    unfold bi Ai κ
    have h2 : Real.sqrt (2:ℝ) ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    calc
      _ ≤ Real.sqrt (N:ℝ)*(2*(Q*(Q*midKappa sc N)*Q*sc.L N^2*(Q*sc.B N^sc.d)*(Q*midG sc N)/(N:ℝ)+Q*(Q*midKappa sc N)*sc.L N*Q^2*(Q^2*sc.B N^(2*sc.d))*(Q*(sc.h N/sc.r N)*midM2 sc N)/(N:ℝ)^2)) := by gcongr
      _ = 2*(Q^5*(midKappa sc N/(N:ℝ)*Real.sqrt (N:ℝ)*(sc.L N^2*sc.B N^sc.d*midG sc N))+Q^7*(midKappa sc N/(N:ℝ)*Real.sqrt (N:ℝ)*(midX sc N*midM2 sc N))) := by rw [hX]; ring
      _ ≤ _ := by
        calc _ ≤ 2*(Q^7*(midKappa sc N/(N:ℝ)*Real.sqrt (N:ℝ)*(sc.L N^2*sc.B N^sc.d*midG sc N))+Q^7*(midKappa sc N/(N:ℝ)*Real.sqrt (N:ℝ)*(midX sc N*midM2 sc N))) := by gcongr
          _ = _ := by ring
  have hBk : Real.sqrt (N:ℝ)*bk ≤ Q^7*Ak := by
    unfold bk Ak κ
    calc _ ≤ Real.sqrt (N:ℝ)*(Q*(Q*midKappa sc N)*sc.L N*Q^2*(Q^2*sc.B N^(2*sc.d))*(Q*(sc.h N/sc.r N)*midM2 sc N)/(N:ℝ)^2) := by gcongr
      _ = _ := by rw [hX]; ring
  have hBj : Real.sqrt (N:ℝ)*bj ≤ Q^7*Aj := by
    unfold bj Aj κ midC2
    calc _ ≤ Real.sqrt (N:ℝ)*(Q*(Q*midKappa sc N)*Real.sqrt (sc.L N)*Q*(Q*sc.B N^sc.d)*(Q*midD sc N)/(N:ℝ)) := by gcongr
      _ = Q^5*(midKappa sc N/(N:ℝ)*Real.sqrt (N:ℝ)*(Real.sqrt (sc.L N)*sc.B N^sc.d)*midD sc N) := by ring
      _ ≤ _ := by gcongr
  have hBik : (N:ℝ)*bik ≤ Q^7*Aik := by
    unfold bik Aik κ
    calc _ ≤ (N:ℝ)*(Q*(Q*midKappa sc N)*sc.L N*Q^2*(Q^2*sc.B N^(2*sc.d))*(Q*(sc.h N/sc.r N)*midM1 sc N)/(N:ℝ)^2) := by gcongr
      _ = _ := by rw [hX]; ring
  have hBij : (N:ℝ)*bij ≤ Q^7*Aij := by
    unfold bij Aij κ midC1
    calc _ ≤ (N:ℝ)*(Q*(Q*midKappa sc N)*sc.L N*Q*(Q*sc.B N^(1+sc.d))*(Q*midD sc N)/(N:ℝ)) := by gcongr
      _ = Q^5*(midKappa sc N/(N:ℝ)*(N:ℝ)*(sc.L N*sc.B N^(1+sc.d))*midD sc N) := by ring
      _ ≤ _ := by gcongr
  have hBijk : (N:ℝ)^((3:ℝ)/2)*bijk ≤ Q^7*Aijk := by
    unfold bijk Aijk κ
    calc _ ≤ (N:ℝ)^((3:ℝ)/2)*(Q*(Q*midKappa sc N)*sc.L N*Q^2*(Q^2*sc.B N^(2*sc.d))*(Q*(sc.h N/sc.r N)*midD sc N)/(N:ℝ)^2) := by gcongr
      _ = _ := by rw [hX]; ring
  have hs : mid2Second sc N=A₀+Ai+Aj+Aik+Aij+Aijk := by unfold mid2Second A₀ Ai Aj Aik Aij Aijk κ; ring
  have ha0 : 0 ≤ A₀ := by unfold A₀ κ midKappa midC2 midM2 midG; positivity
  have hai : 0 ≤ Ai := by unfold Ai κ midKappa midX midC2 midM2 midG; positivity
  have hak : 0 ≤ Ak := by unfold Ak κ midKappa midX midC2 midM2 midG; positivity
  have haj : 0 ≤ Aj := by unfold Aj κ midKappa midC2 midD; positivity
  have haik : 0 ≤ Aik := by unfold Aik κ midKappa midX midC2 midM1 midD; positivity
  have haij : 0 ≤ Aij := by unfold Aij κ midKappa midC1 midD; positivity
  have haijk : 0 ≤ Aijk := by unfold Aijk κ midKappa midX midC2 midD; positivity
  have hak' : Ak ≤ Ai := by
    unfold Ak Ai
    rw [mul_assoc (κ*Real.sqrt (N:ℝ))]
    apply mul_le_mul_of_nonneg_left _ (by unfold κ; positivity)
    exact le_add_of_nonneg_left (by positivity)
  let E := 2*Q^7*mid2Second sc N
  have hE : 0 ≤ E := by unfold E; rw [hs]; positivity
  have hbound (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ mid2Second sc N) : Q^7*a ≤ E := by
    unfold E
    calc _ ≤ Q^7*mid2Second sc N := by gcongr; exact hab.trans hb
      _ ≤ _ := by
        have h : 0 ≤ Q^7*mid2Second sc N := by rw [hs]; positivity
        nlinarith only [h]
  have hb0 : b₀ ≤ E := hB0.trans (hbound A₀ A₀ ha0 le_rfl (by rw [hs]; linarith))
  have hbi : Real.sqrt (N:ℝ)*bi ≤ E := hBi.trans (by unfold E; gcongr; rw [hs]; linarith)
  have hbk : Real.sqrt (N:ℝ)*bk ≤ E := hBk.trans (hbound Ak Ai hak hak' (by rw [hs]; linarith))
  have hbj : Real.sqrt (N:ℝ)*bj ≤ E := hBj.trans (hbound Aj Aj haj le_rfl (by rw [hs]; linarith))
  have hbik : (N:ℝ)*bik ≤ E := hBik.trans (hbound Aik Aik haik le_rfl (by rw [hs]; linarith))
  have hbij : (N:ℝ)*bij ≤ E := hBij.trans (hbound Aij Aij haij le_rfl (by rw [hs]; linarith))
  have hbijk : (N:ℝ)^((3:ℝ)/2)*bijk ≤ E := hBijk.trans (hbound Aijk Aijk haijk le_rfl (by rw [hs]; linarith))
  have h0 : b₀^2 ≤ E^2 := pow_le_pow_left₀ (by unfold b₀; positivity) hb0 2
  have hi : (Real.sqrt (N:ℝ)*bi)^2 ≤ E^2 := pow_le_pow_left₀ (by unfold bi; positivity) hbi 2
  have hk : (Real.sqrt (N:ℝ)*bk)^2 ≤ E^2 := pow_le_pow_left₀ (by unfold bk; positivity) hbk 2
  have hj : (Real.sqrt (N:ℝ)*bj)^2 ≤ E^2 := pow_le_pow_left₀ (by unfold bj; positivity) hbj 2
  have hik : ((N:ℝ)*bik)^2 ≤ E^2 := pow_le_pow_left₀ (by unfold bik; positivity) hbik 2
  have hij : ((N:ℝ)*bij)^2 ≤ E^2 := pow_le_pow_left₀ (by unfold bij; positivity) hbij 2
  have hijk : ((N:ℝ)^((3:ℝ)/2)*bijk)^2 ≤ E^2 := pow_le_pow_left₀ (by unfold bijk; positivity) hbijk 2
  rw [mul_pow,Real.sq_sqrt hn.le] at hi hk hj
  rw [mul_pow] at hik hij hijk
  rw [←Real.rpow_natCast ((N:ℝ)^((3:ℝ)/2)) 2,←Real.rpow_mul hn.le,show (3:ℝ)/2*(2:ℕ)=(3:ℕ) by norm_num,Real.rpow_natCast] at hijk
  rw [show Real.sqrt 1536*(2*Q^7)*mid2Second sc N=Real.sqrt 1536*E by unfold E; ring]
  rw [show (Real.sqrt 1536*E)^2 = 1536*E^2 by rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1536)]]
  nlinarith only [h0,hi,hj,hk,hik,hij,hijk]
end RieszChaos.ProofsB

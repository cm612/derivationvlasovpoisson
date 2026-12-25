module
public import ChaosF.Section4.Proofs.ContactGateCount
public import ChaosF.Section4.Proofs.ContactArithmetic

@[expose] public section
namespace ChaosF.Proofs
open Set Classical
set_option backward.isDefEq.respectTransparency false

noncomputable def contactRPlus (N : ℕ) : ℝ := max (scd N) (hc (scH N) N*scW N)

/-- Exact wide contact test scales on the inner step. -/
theorem contact_step_scales (N : ℕ) (hN : 1≤N) :
    hc (scH N) N=(N:ℝ)^(-(279816:ℝ)/1000000) ∧
    contactRPlus N=hc (scH N) N*scW N ∧
    contactRPlus N=(N:ℝ)^(-(360092:ℝ)/1000000) ∧
    (N:ℝ)*hc (scH N) N*(contactRPlus N)^2=1 ∧
    0<contactRPlus N ∧ contactRPlus N≤hc (scH N) N ∧ hc (scH N) N≤scH N := by
  let n : ℝ := N
  have hn : 1≤n := by dsimp [n]; exact_mod_cast hN
  have hn0 : 0<n := by linarith
  have hW : scW N=n^(-(80276:ℝ)/1000000) := by unfold scW powScale eta; dsimp [n]; norm_num
  have hh : scH N=n^(-(260880:ℝ)/1000000) := by unfold scH powScale eta; dsimp [n]; norm_num
  have hd : scd N=n^(-(370559:ℝ)/1000000) := by unfold scd powScale eta; dsimp [n]; norm_num
  have hhc : hc (scH N) N=n^(-(279816:ℝ)/1000000) := by
    unfold hc
    rw [hh,scD,hW,←Real.rpow_mul hn0.le,←Real.rpow_add hn0]
    rw [show -(1/3:ℝ)+ (-(80276:ℝ)/1000000)*(-(2/3:ℝ))=-(279816:ℝ)/1000000 by norm_num]
    exact min_eq_right (Real.rpow_le_rpow_of_exponent_le hn (by norm_num))
  have hr : hc (scH N) N*scW N=n^(-(360092:ℝ)/1000000) := by
    rw [hhc,hW,←Real.rpow_add hn0]; congr 1; norm_num
  have hR : contactRPlus N=hc (scH N) N*scW N := by
    unfold contactRPlus
    exact max_eq_right (by rw [hd,hr]; exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num))
  refine ⟨hhc,hR,hR.trans hr,?_,by rw [hR,hr]; positivity,?_,min_le_left _ _⟩
  · rw [hR,hr,hhc]
    change n*n^(-(279816:ℝ)/1000000)*(n^(-(360092:ℝ)/1000000))^2=1
    calc
      _ = n^(1:ℝ)*n^(-(279816:ℝ)/1000000)*(n^(-(360092:ℝ)/1000000))^2 := by rw [Real.rpow_one]
      _ = n^(0:ℝ) := by
        rw [←Real.rpow_natCast,←Real.rpow_mul hn0.le,←Real.rpow_add hn0,←Real.rpow_add hn0]
        congr 1; norm_num
      _ = _ := by simp
  · rw [hR,hr,hhc]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)

/-- The signed scalar gain after dividing by the speed scale squared
still has a power to spare, uniformly for all k≤CR p. -/
theorem contact_step_gain (N : ℕ) (hN : 1≤N) (β CR : ℝ) (hβ : BetaRange β) (hCR : 1≤CR)
    (P : Work.Pars) (hU : P.U=scW N) (hε : P.ε=coreRadius β N)
    (hk0 : 0≤P.k) (hk : P.k≤CR*likelihoodScale N) :
    (N:ℝ)^eta * Work.gain P N / scW N^2 ≤ 2*CR*P.k := by
  by_cases hkzero : P.k=0
  · simp [Work.gain,hkzero,Real.zero_rpow (by norm_num : (3/2:ℝ)≠0)]
  have hkp : 0<P.k := lt_of_le_of_ne hk0 (Ne.symm hkzero)
  have hn : (1:ℝ)≤N := by exact_mod_cast hN
  have hW : 0<scW N := by unfold scW powScale; positivity
  have hp : 0≤likelihoodScale N := by unfold likelihoodScale; positivity
  have hs : 0≤Work.s P N := Real.sqrt_nonneg _
  have hq : 0≤charge N := by unfold RepulsiveChaos.charge; positivity
  have he : 0<P.ε := by rw [hε]; unfold coreRadius; positivity
  have hs2 : Work.s P N^2=charge N/P.ε := Real.sq_sqrt (div_nonneg hq he.le)
  obtain ⟨h1,h2⟩ := contact_gain_small N hN β hβ
  have hkroot : Real.sqrt P.k≤CR*likelihoodScale N^(1/2:ℝ) := by
    calc
      _ ≤ Real.sqrt (CR*likelihoodScale N) := Real.sqrt_le_sqrt hk
      _ = Real.sqrt CR * likelihoodScale N^(1/2:ℝ) := by rw [Real.sqrt_mul (by linarith : 0≤CR)]; simp only [Real.sqrt_eq_rpow]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
          apply (Real.sqrt_le_iff.mpr)
          refine ⟨by linarith,?_⟩
          nlinarith [mul_nonneg (show 0≤CR by linarith) (show 0≤CR-1 by linarith)])
        (by positivity)
  have hsk : Real.sqrt P.k*Work.s P N/scW N≤CR*(N:ℝ)^(-(665:ℝ)/10000000) := by
    calc
      _ ≤ (CR*likelihoodScale N^(1/2:ℝ))*Work.s P N/scW N :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hkroot hs) hW.le
      _ = CR*(likelihoodScale N^(1/2:ℝ)*Real.sqrt (charge N/coreRadius β N)/scW N) := by
        unfold Work.s; rw [hε]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by linarith)
  have hss : P.k*(Work.s P N/scW N)^2≤CR*(N:ℝ)^(-(133:ℝ)/1000000) := by
    rw [div_pow,hs2,hε]
    exact contact_jump_small CR hCR N hN β P.k hβ hk
  have h3 : P.k^(3/2:ℝ)=P.k*Real.sqrt P.k := by
    rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hkp,Real.rpow_one,←Real.sqrt_eq_rpow]
  -- Rewrite the gain without the outer size factor.
  unfold Work.gain
  rw [hU,h3]
  calc
    _ = P.k*((N:ℝ)^eta*(Real.sqrt P.k*Work.s P N/scW N+P.k*(Work.s P N/scW N)^2)) := by field_simp <;> ring
    _ ≤ P.k*((N:ℝ)^eta*(CR*(N:ℝ)^(-(665:ℝ)/10000000)+CR*(N:ℝ)^(-(133:ℝ)/1000000))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hsk hss) (by positivity)) hk0
    _ ≤ _ := by
      have hn0 : (0:ℝ)<N := lt_of_lt_of_le zero_lt_one hn
      have ha : (N:ℝ)^eta*(N:ℝ)^(-(665:ℝ)/10000000)≤1 := by
        rw [←Real.rpow_add hn0]; exact Real.rpow_le_one_of_one_le_of_nonpos hn (by unfold eta; norm_num)
      have hb : (N:ℝ)^eta*(N:ℝ)^(-(133:ℝ)/1000000)≤1 := by
        rw [←Real.rpow_add hn0]; exact Real.rpow_le_one_of_one_le_of_nonpos hn (by unfold eta; norm_num)
      have hinner : (N:ℝ)^eta*(CR*(N:ℝ)^(-(665:ℝ)/10000000)+CR*(N:ℝ)^(-(133:ℝ)/1000000))≤2*CR := by
        rw [mul_add,show (N:ℝ)^eta*(CR*(N:ℝ)^(-(665:ℝ)/10000000))=CR*((N:ℝ)^eta*(N:ℝ)^(-(665:ℝ)/10000000)) by ring,
          show (N:ℝ)^eta*(CR*(N:ℝ)^(-(133:ℝ)/1000000))=CR*((N:ℝ)^eta*(N:ℝ)^(-(133:ℝ)/1000000)) by ring]
        linarith [mul_le_mul_of_nonneg_left ha (show 0≤CR by linarith),mul_le_mul_of_nonneg_left hb (show 0≤CR by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hinner hk0]

end ChaosF.Proofs

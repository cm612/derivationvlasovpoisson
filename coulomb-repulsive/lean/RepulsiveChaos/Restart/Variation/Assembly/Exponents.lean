module
public import RepulsiveChaos.Restart.Variation.Assembly.Defs
public import RepulsiveChaos.Restart.Shell.Arith
public import RepulsiveChaos.Restart.Pure.Canon

@[expose] public section
namespace RepulsiveChaos.VariationAssembly
open MeasureTheory Set Classical

/-- VA1: uniform radius-ratio algebra, including the soft inner core. -/
theorem shell_scale_ratios (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (late : Bool) (r : ℝ), 0 < r → r ≤ radiusR δ N →
      0 ≤ shellU δ N r ∧ 0 < shellEll δ N late r ∧
      shellU δ N r*(1+shellMass δ N late r)*(1+likelihoodScale δ N*(spacingD N)^2/shellEll δ N late r) ≤
        charge N/coreRadius δ N+avgTau δ N*radiusR δ N+
          likelihoodScale δ N*(spacingD N)^2*(coreM δ N*avgTau δ N+(avgTau δ N)^2) ∧
      shellU δ N r*(1+shellMass δ N late r)/shellEll δ N late r ≤ coreM δ N*avgTau δ N+(avgTau δ N)^2 ∧
      shellU δ N r*shellMass δ N late r/(shellEll δ N late r)^2 ≤ (avgTau δ N)^3/coreRadius δ N := by
  obtain ⟨N₀,hN₀⟩ := shell_scale_facts δ hδ hδ'
  refine ⟨max N₀ 2,?_⟩
  intro N hN late r hr hrR
  obtain ⟨_,_,_,_,_,_,hRτ,hστ,_⟩ := hN₀ N (by omega) late
  let q := charge N
  let a := max r (coreRadius δ N)
  let e := coreRadius δ N
  let t := lagEnd δ N late
  let τ := avgTau δ N
  let R := radiusR δ N
  let p := likelihoodScale δ N
  let D := spacingD N
  let U := shellU δ N r
  let l := shellEll δ N late r
  let m := shellMass δ N late r
  let M := coreM δ N
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hq : 0<q := by unfold q charge;positivity
  have he : 0<e := by unfold e coreRadius;positivity
  have hR : 0<R := hr.trans_le hrR
  have ht : 0<t := hR.trans_le hRτ
  have hτ : 0<τ := ht.trans_le hστ
  have ha : 0<a := hr.trans_le (le_max_left _ _)
  have hra : r≤a := le_max_left _ _
  have hea : e≤a := le_max_right _ _
  have hl : 0<l := by unfold l shellEll; exact div_pos hr ht
  have hU : 0≤U := by unfold U shellU;positivity
  have hm : 0≤m := by unfold m shellMass;positivity
  have hrea : r*e≤a^2 := by nlinarith only [mul_le_mul hra hea he.le ha.le]
  have hr2 : r^2≤a^2 := pow_le_pow_left₀ hr.le hra 2
  have he2 : e^2≤a^2 := pow_le_pow_left₀ he.le hea 2
  have h1 : U≤q/e := by
    change q*r/a^2≤q/e
    rw [div_le_div_iff₀ (by positivity) he]
    nlinarith only [mul_le_mul_of_nonneg_left hrea hq.le]
  have h2 : U*m≤τ*R := by
    have heq : U*m=t*r*(r^2/a^2) := by
      change (q*r/a^2)*((N:ℝ)*t*r^2)=_
      unfold q charge
      field_simp [hn.ne',ha.ne'] <;> ring
    rw [heq]
    refine (mul_le_of_le_one_right (mul_nonneg ht.le hr.le) ((div_le_one (by positivity)).mpr hr2)).trans ?_
    exact mul_le_mul hστ hrR hr.le hτ.le
  have h3 : U/l≤M*τ := by
    have heq : U/l=q*t/a^2 := by unfold U l shellU shellEll q t a;field_simp
    rw [heq]
    calc q*t/a^2 ≤ q*τ/a^2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hστ hq.le) (by positivity)
      _ ≤ q*τ/e^2 := div_le_div_of_nonneg_left (by positivity) (by positivity) he2
      _ = M*τ := by unfold M coreM e q;ring
  have h4 : U*m/l≤τ^2 := by
    have heq : U*m/l=t^2*(r^2/a^2) := by
      change (q*r/a^2)*((N:ℝ)*t*r^2)/(r/t)=_
      unfold q charge
      field_simp [hn.ne',ha.ne',ht.ne',hr.ne'] <;> ring
    rw [heq]
    exact (mul_le_of_le_one_right (sq_nonneg t) ((div_le_one (by positivity)).mpr hr2)).trans (pow_le_pow_left₀ ht.le hστ 2)
  have h5 : U*m/l^2≤τ^3/e := by
    have heq : U*m/l^2=t^3*(r/a^2) := by
      change (q*r/a^2)*((N:ℝ)*t*r^2)/(r/t)^2=_
      unfold q charge
      field_simp [hn.ne',ha.ne',ht.ne',hr.ne'] <;> ring
    rw [heq]
    have hrr : r/a^2≤1/e := by rw [div_le_div_iff₀ (by positivity) he]; nlinarith only [hrea]
    exact (mul_le_mul (pow_le_pow_left₀ ht.le hστ 3) hrr (by positivity) (by positivity)).trans_eq (by ring)
  refine ⟨hU,hl,?_,?_,h5⟩
  · change U*(1+m)*(1+p*D^2/l)≤q/e+τ*R+p*D^2*(M*τ+τ^2)
    have hs : U/l+U*m/l≤M*τ+τ^2 := add_le_add h3 h4
    rw [show U*(1+m)*(1+p*D^2/l)=U+U*m+p*D^2*(U/l+U*m/l) by ring]
    exact add_le_add (add_le_add h1 h2) (mul_le_mul_of_nonneg_left hs (by unfold p likelihoodScale;positivity))
  · change U*(1+m)/l≤M*τ+τ^2
    rw [show U*(1+m)/l=U/l+U*m/l by ring]
    exact add_le_add h3 h4

/-- VA2: the exact factor gains obtained by power comparison. -/
theorem scale_gains (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      1 ≤ likelihoodScale δ N ∧
      charge N/coreRadius δ N+avgTau δ N*radiusR δ N+
          likelihoodScale δ N*(spacingD N)^2*(coreM δ N*avgTau δ N+(avgTau δ N)^2) ≤
        4*spacingD N*(N:ℝ)^(-δ/12) ∧
      coreM δ N*(avgTau δ N)^3+(avgTau δ N)^4 ≤ 2*likelihoodScale δ N*spacingD N*(N:ℝ)^(-δ/12) ∧
      (avgTau δ N)^3/coreRadius δ N ≤ likelihoodScale δ N*(N:ℝ)^(-δ/12) ∧
      spacingD N*(avgTau δ N)^2+radiusR δ N+avgTau δ N*spacingD N/radiusR δ N ≤
        3*likelihoodScale δ N*spacingD N*(N:ℝ)^(-δ/12) ∧
      coreM δ N*avgTau δ N+(avgTau δ N)^2 ≤ N := by
  refine ⟨4,?_⟩
  intro N hN
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have h4 : (4:ℝ)≤N := by exact_mod_cast hN
  have h1 : 1≤likelihoodScale δ N := by
    unfold likelihoodScale
    exact Real.one_le_rpow hn1 (by linarith)
  let D := spacingD N
  let p := likelihoodScale δ N
  let τ := avgTau δ N
  let R := radiusR δ N
  let M := coreM δ N
  let e := coreRadius δ N
  let q := charge N
  let x := (N:ℝ)^(-δ/12)
  have hqa : q/e≤D*x := by
    unfold q e D x charge coreRadius spacingD
    rw [← Real.rpow_neg_one,← Real.rpow_sub hn,← Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hτR : τ*R≤D*x := by
    unfold τ R D x avgTau radiusR spacingD
    rw [← Real.rpow_add hn,← Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hM : M=(N:ℝ)^(1/3-2*δ) := by
    unfold M coreM charge coreRadius
    rw [← Real.rpow_neg_one,← Real.rpow_mul_natCast hn.le,← Real.rpow_sub hn]
    congr 1; ring
  have ha : p*D^2*(M*τ)≤D*x := by
    rw [hM]
    unfold p D τ x likelihoodScale spacingD avgTau
    simp only [← Real.rpow_mul_natCast hn.le,← Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hb : p*D^2*τ^2≤D*x := by
    unfold p D τ x likelihoodScale spacingD avgTau
    simp only [← Real.rpow_mul_natCast hn.le,← Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hc : M*τ^3≤p*D*x := by
    rw [hM]
    unfold p D τ x likelihoodScale spacingD avgTau
    simp only [← Real.rpow_mul_natCast hn.le,← Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hd : τ^4≤p*D*x := by
    unfold p D τ x likelihoodScale spacingD avgTau
    simp only [← Real.rpow_mul_natCast hn.le,← Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have he : τ^3/e≤p*x := by
    unfold p τ e x likelihoodScale avgTau coreRadius
    simp only [← Real.rpow_mul_natCast hn.le,← Real.rpow_add hn,← Real.rpow_sub hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hf : D*τ^2≤p*D*x := by
    unfold p D τ x likelihoodScale spacingD avgTau
    simp only [← Real.rpow_mul_natCast hn.le,← Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hg : R≤p*D*x := by
    unfold p D R x likelihoodScale spacingD radiusR
    simp only [← Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hh : τ*D/R≤p*D*x := by
    unfold p D τ R x likelihoodScale spacingD avgTau radiusR
    simp only [← Real.rpow_add hn,← Real.rpow_sub hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hmτ : M*τ≤(N:ℝ)^(1/2:ℝ) := by
    rw [hM];unfold τ avgTau
    rw [← Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hsqrt : (N:ℝ)^(1/2:ℝ)≤(N:ℝ)/2 := by
    rw [← Real.sqrt_eq_rpow]
    have hs := Real.sq_sqrt hn.le
    have h := Real.sqrt_nonneg (N:ℝ)
    have hS : (2:ℝ)≤Real.sqrt N := by
      rw [← Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]
      exact Real.sqrt_le_sqrt (by norm_num; linarith)
    nlinarith only [hs,mul_nonneg h (sub_nonneg.mpr hS)]
  have hτ2 : τ^2≤1 := by
    unfold τ avgTau
    rw [← Real.rpow_mul_natCast hn.le]
    exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by push_cast;linarith)
  refine ⟨h1,?_,?_,he,?_,?_⟩
  · change q/e+τ*R+p*D^2*(M*τ+τ^2)≤4*D*x
    nlinarith only [hqa,hτR,ha,hb]
  · change M*τ^3+τ^4≤2*p*D*x
    linarith
  · change D*τ^2+R+τ*D/R≤3*p*D*x
    linarith
  · change M*τ+τ^2≤N
    linarith [hmτ.trans hsqrt,hτ2]

set_option maxHeartbeats 1200000 in
/-- VA4: strict gain is uniform in the logarithmic list constants. -/
theorem numeric_profile (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (Bg Bm Cgg BI B C₁ Cb : ℝ) (hBg : 0 ≤ Bg) (hBm : 0 ≤ Bm) (hCgg : 0 ≤ Cgg) (hBI : 0 ≤ BI) (hB : 0 ≤ B) (hC₁ : 0 ≤ C₁)
    (hCb : 0 ≤ Cb) (Kb : ℕ) (η₅ η₆ : ℝ) (hη₅ : 0 < η₅) (hη₆ : 0 < η₆) :
    ∃ γf : ℝ, 0 < γf ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (late : Bool) (r : ℝ), 0 < r → r ≤ radiusR δ N → (N:ℝ)^(-5:ℝ) ≤ r →
      NumProfile δ N (shellU δ N r) (shellEll δ N late r) (shellMass δ N late r) (lagEnd δ N late)
        Bg Bm Cgg BI B C₁ Cb Kb (δ/24) γf η₅ η₆ := by
  let g := min η₅ (min η₆ (δ/24))
  have hg : 0<g := lt_min hη₅ (lt_min hη₆ (by positivity))
  have hg5 : g≤η₅ := min_le_left _ _
  have hg6 : g≤η₆ := (min_le_right _ _).trans (min_le_left _ _)
  have hgδ : g≤δ/24 := (min_le_right _ _).trans (min_le_right _ _)
  let K := 4*Bg*Cb^2+16*Bm*C₁*Cb^2+2*Cb^2+16*Bm*C₁^2*Cb+
      (Bg+2*C₁*Bm)*Cb*(3+4*(1+B))+1
  have hK : 0≤K := by unfold K;positivity
  let Kcap := Cgg*(1+2*B)+Bm*(4*C₁*(1+2*B))*BI+1
  have hKcap : 0≤Kcap := by unfold Kcap;positivity
  obtain ⟨N₁,hRatio⟩ := shell_scale_ratios δ hδ hδ'
  obtain ⟨N₂,hGain⟩ := scale_gains δ hδ hδ'
  obtain ⟨N₃,hFact⟩ := shell_scale_facts δ hδ hδ'
  obtain ⟨N₄,hPoly⟩ := polylog_le_rpow (δ/24) K (by positivity) (2*Kb) hK
  obtain ⟨N₅,hFinal⟩ := polylog_le_rpow (g/2) 25 (by positivity) 0 (by norm_num)
  refine ⟨g/2,by positivity,N₁+N₂+N₃+N₄+N₅+⌈Kcap⌉₊+2,?_⟩
  intro N hN late r hr hrR hr5
  obtain ⟨hU,hell,hratio,hdiv,hmass⟩ := hRatio N (by omega) late r hr hrR
  obtain ⟨hp,hgain,hvar,hmean,hrep,hcap⟩ := hGain N (by omega)
  obtain ⟨_,_,_,hτ1,_,_,hRt,htτ,_⟩ := hFact N (by omega) late
  let L := logScale N
  let p := likelihoodScale δ N
  let D := spacingD N
  let U := shellU δ N r
  let l := shellEll δ N late r
  let m := shellMass δ N late r
  let t := lagEnd δ N late
  let τ := avgTau δ N
  let R := radiusR δ N
  let M := coreM δ N
  let Λ := Cb*L^Kb
  let x := (N:ℝ)^(-δ/12)
  let y := (N:ℝ)^(-δ/24)
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hL : 1≤L := StepRest.step_logScale_one_le (by omega)
  have hL0 : 0≤L := by linarith
  have hD : 0≤D := by unfold D spacingD;positivity
  have hD1 : D≤1 := by unfold D spacingD;exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
  have ht : 0<t := by unfold t lagEnd;split <;> first | (unfold avgTau;positivity) | (unfold radiusR;positivity)
  have hτ : 0<τ := ht.trans_le htτ
  have hm : 0≤m := by unfold m shellMass;positivity
  have hΛ : 0≤Λ := by unfold Λ;positivity
  have hl1 : l≤1 := (div_le_one ht).mpr (hrR.trans hRt)
  have hM : 0≤M := by unfold M coreM charge;positivity
  have hx : 0≤x := by unfold x;positivity
  have hy : 0≤y := by unfold y;positivity
  have hpn : 0≤p := by linarith
  have hSum : U*(1+m)*(1+p*D^2/l)≤4*D*x := hratio.trans hgain
  have hdivcap : U/l≤(N:ℝ) := by
    have h := mul_le_mul_of_nonneg_right (show 1≤1+m by linarith) (div_nonneg hU hell.le)
    calc U/l = (U/l)*1 := by ring
      _ ≤ (U/l)*(1+m) := mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hU hell.le)
      _ = U*(1+m)/l := by ring
      _≤M*τ+τ^2 := hdiv
      _≤_ := hcap
  have hvar' : M*t^3+t^4≤2*p*D*x :=
    (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le htτ 3) hM) (pow_le_pow_left₀ ht.le htτ 4)).trans hvar
  have hrp : D*t^2+R+τ*D/R≤3*p*D*x :=
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le htτ 2) hD) (le_rfl : R≤R)) (le_rfl : τ*D/R≤τ*D/R)).trans hrep
  have hΛpower : L^Kb≤L^(2*Kb) := pow_le_pow_right₀ hL (by omega)
  have hPoly0 := hPoly N (by omega)
  have hAbsorb : K*L^(2*Kb)*x≤y := by
    have hx'' : x=y*y := by unfold x y;rw [← Real.rpow_add hn];congr 1;ring
    rw [hx'']
    have hh := mul_le_mul_of_nonneg_right hPoly0 (mul_nonneg hy hy)
    have he : (N:ℝ)^(δ/24)*(y*y)=y := by
      unfold y;rw [← Real.rpow_add hn,← Real.rpow_add hn];congr 1;ring
    calc K*L^(2*Kb)*(y*y)≤(N:ℝ)^(δ/24)*(y*y) := hh
      _=y := he
  have absorb (c : ℝ) (hcn : 0≤c) (hcK : c≤K) (j : ℕ) (hj : j≤2*Kb) :
      c*L^j*x≤y := by
    exact (mul_le_mul_of_nonneg_right (mul_le_mul hcK (pow_le_pow_right₀ hL hj) (by positivity) hK) hx).trans hAbsorb
  have hA1 : 4*Bg*Cb^2≤K := by unfold K; nlinarith only [show 0≤16*Bm*C₁*Cb^2+2*Cb^2+16*Bm*C₁^2*Cb+(Bg+2*C₁*Bm)*Cb*(3+4*(1+B))+1 by positivity]
  have hA2 : 16*Bm*C₁*Cb^2≤K := by unfold K;nlinarith only [show 0≤4*Bg*Cb^2+2*Cb^2+16*Bm*C₁^2*Cb+(Bg+2*C₁*Bm)*Cb*(3+4*(1+B))+1 by positivity]
  have hA3 : 2*Cb^2≤K := by unfold K;nlinarith only [show 0≤4*Bg*Cb^2+16*Bm*C₁*Cb^2+16*Bm*C₁^2*Cb+(Bg+2*C₁*Bm)*Cb*(3+4*(1+B))+1 by positivity]
  have hA4 : 16*Bm*C₁^2*Cb≤K := by unfold K;nlinarith only [show 0≤4*Bg*Cb^2+16*Bm*C₁*Cb^2+2*Cb^2+(Bg+2*C₁*Bm)*Cb*(3+4*(1+B))+1 by positivity]
  have hA5 : (Bg+2*C₁*Bm)*Cb*(3+4*(1+B))≤K := by unfold K;nlinarith only [show 0≤4*Bg*Cb^2+16*Bm*C₁*Cb^2+2*Cb^2+16*Bm*C₁^2*Cb+1 by positivity]
  have hSupS : Bg*(U/l)*(Λ*(l+p*D^2))*(Λ*(1+m))≤D*y := by
    calc _ = Bg*Cb^2*L^(2*Kb)*(U*(1+m)*(1+p*D^2/l)) := by unfold Λ;rw [Nat.mul_comm 2 Kb,pow_mul];field_simp [show l≠0 from hell.ne'] <;> ring
      _ ≤ Bg*Cb^2*L^(2*Kb)*(4*D*x) := mul_le_mul_of_nonneg_left hSum (by positivity)
      _ = D*(4*Bg*Cb^2*L^(2*Kb)*x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (absorb _ (by positivity) hA1 _ le_rfl) hD
  have hSupP : Bm*U*(4*C₁*(Λ*(l+p*D^2))/l)*(Λ*(1+m))≤D*y := by
    calc _ = (4*Bm*C₁*Cb^2)*L^(2*Kb)*(U*(1+m)*(1+p*D^2/l)) := by unfold Λ;rw [Nat.mul_comm 2 Kb,pow_mul];field_simp [show l≠0 from hell.ne'] <;> ring
      _ ≤ (4*Bm*C₁*Cb^2)*L^(2*Kb)*(4*D*x) := mul_le_mul_of_nonneg_left hSum (by positivity)
      _ = D*(16*Bm*C₁*Cb^2*L^(2*Kb)*x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (absorb _ (by positivity) hA2 _ le_rfl) hD
  have hVar : (Λ*D)*(Λ*(M*t^3+t^4))≤p*y*D^2 := by
    calc _ ≤ Λ*D*(Λ*(2*p*D*x)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvar' hΛ) (by positivity)
      _ = p*D^2*(2*Cb^2*L^(2*Kb)*x) := by unfold Λ;rw [Nat.mul_comm 2 Kb,pow_mul];ring
      _ ≤ p*D^2*y := mul_le_mul_of_nonneg_left (absorb _ (by positivity) hA3 _ le_rfl) (by positivity)
      _ = _ := by ring
  have hMean : Bm*U*m*(4*C₁/l)^2*(Λ*D)≤p*y*D := by
    calc _ = (Bm*(4*C₁)^2*Λ*D)*(U*m/l^2) := by ring
      _ ≤ (Bm*(4*C₁)^2*Λ*D)*(τ^3/coreRadius δ N) := mul_le_mul_of_nonneg_left hmass (by positivity)
      _ ≤ (Bm*(4*C₁)^2*Λ*D)*(p*x) := mul_le_mul_of_nonneg_left hmean (by positivity)
      _ = p*D*(16*Bm*C₁^2*Cb*L^Kb*x) := by unfold Λ;ring
      _ ≤ p*D*y := mul_le_mul_of_nonneg_left (absorb _ (by positivity) hA4 _ (by omega)) (by positivity)
      _ = _ := by ring
  have hRepTerm : U/l*(1+m)*(l+B*D^2)≤(1+B)*(U*(1+m)*(1+p*D^2/l)) := by
    have h1 : l+B*D^2≤(1+B)*(l+p*D^2) := by nlinarith only [mul_nonneg hB hell.le,mul_nonneg (show 0≤p-1 by linarith) (sq_nonneg D),mul_nonneg hB (mul_nonneg (show 0≤p-1 by linarith) (sq_nonneg D)),sq_nonneg D]
    calc _ ≤ U/l*(1+m)*((1+B)*(l+p*D^2)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by field_simp [show l≠0 from hell.ne']
  have hRep : (Bg+2*C₁*Bm)*(Λ*((D*t^2+R+τ*D/R)+p*(U/l*(1+m)*(l+B*D^2))))≤p*D*y := by
    have hh : _ ≤ (3+4*(1+B))*p*D*x :=
      (add_le_add hrp (mul_le_mul_of_nonneg_left (hRepTerm.trans (mul_le_mul_of_nonneg_left hSum (by positivity))) hpn)).trans_eq (by ring)
    calc _ ≤ (Bg+2*C₁*Bm)*(Λ*((3+4*(1+B))*p*D*x)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hΛ) (by positivity)
      _ = p*D*((Bg+2*C₁*Bm)*Cb*(3+4*(1+B))*L^Kb*x) := by unfold Λ;ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (absorb _ (by positivity) hA5 _ (by omega)) (by positivity)
  have hKcapN : Kcap≤N := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Kcap⌉₊≤N by omega))
  have hcl : l+2*(B*D^2)≤1+2*B := by nlinarith only [hl1,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD hD1 2) hB]
  have hClS : Cgg*(1+2*B)≤(N:ℝ) := by unfold Kcap at hKcapN;nlinarith only [hKcapN,show 0≤Bm*(4*C₁*(1+2*B))*BI+1 by positivity]
  have hClP : Bm*(4*C₁*(1+2*B))*BI≤(N:ℝ) := by unfold Kcap at hKcapN;nlinarith only [hKcapN,show 0≤Cgg*(1+2*B)+1 by positivity]
  have hCrS : (N:ℝ)^3*(Cgg*(U/l))*(l+2*(B*D^2))≤(N:ℝ)^5 := by
    calc _ ≤ (N:ℝ)^3*(Cgg*N)*(1+2*B) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdivcap hCgg) (by positivity)) hcl (by positivity) (by positivity)
      _ = (N:ℝ)^4*(Cgg*(1+2*B)) := by ring
      _ ≤ (N:ℝ)^4*N := mul_le_mul_of_nonneg_left hClS (by positivity)
      _ = _ := by ring
  have hCrP : (N:ℝ)^2*(Bm*U*(4*C₁*((N:ℝ)*(l+2*(B*D^2)))/l)*BI)≤(N:ℝ)^10 := by
    calc _ = (N:ℝ)^3*(U/l)*(Bm*(4*C₁*(l+2*(B*D^2)))*BI) := by ring
      _ ≤ (N:ℝ)^3*N*(Bm*(4*C₁*(1+2*B))*BI) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hdivcap (by positivity))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcl (by positivity)) hBm) hBI) (by positivity) (by positivity)
      _ ≤ (N:ℝ)^3*N*N := mul_le_mul_of_nonneg_left hClP (by positivity)
      _ = (N:ℝ)^5 := by ring
      _ ≤ _ := pow_le_pow_right₀ hn1 (by omega)
  have hPow : (N:ℝ)^((1/6-δ/8)-δ/24)=p*y := by unfold p y likelihoodScale;rw [← Real.rpow_add hn];congr 1;ring
  have hF (η : ℝ) (hgη : g≤η) (k : ℕ) (hk : k≤10) :
      8*(p*D*(N:ℝ)^(-η))+8*(2*(N:ℝ)^(-100:ℤ)*(N:ℝ)^k)+p*D*y≤p*D*(N:ℝ)^(-(g/2)) := by
    let v := (N:ℝ)^(-g)
    have hv : 0≤v := by unfold v;positivity
    have hη := Real.rpow_le_rpow_of_exponent_le hn1 (show -η≤-g by linarith)
    have hyv := Real.rpow_le_rpow_of_exponent_le hn1 (show -δ/24≤-g by linarith)
    have hCr : (N:ℝ)^(-100:ℤ)*(N:ℝ)^k≤p*D*v := by
      rw [← Real.rpow_intCast,← Real.rpow_natCast,← Real.rpow_add hn]
      unfold p D v likelihoodScale spacingD
      simp only [← Real.rpow_add hn]
      have hkr : (k:ℝ)≤10 := by exact_mod_cast hk
      apply Real.rpow_le_rpow_of_exponent_le hn1
      push_cast
      norm_num
      linarith
    have hF' := hFinal N (by omega)
    simp only [pow_zero,mul_one] at hF'
    have hEnd : 25*p*D*v≤p*D*(N:ℝ)^(-(g/2)) := by
      have htmp := mul_le_mul_of_nonneg_right hF' (mul_nonneg (mul_nonneg hpn hD) hv)
      have hEq : (N:ℝ)^(g/2)*v=(N:ℝ)^(-(g/2)) := by unfold v;rw [← Real.rpow_add hn];congr 1;ring
      calc _ ≤ (N:ℝ)^(g/2)*(p*D*v) := by simpa only [mul_assoc] using htmp
        _ = _ := by rw [← hEq];ring
    refine le_trans ?_ hEnd
    nlinarith only [mul_le_mul_of_nonneg_left hη (mul_nonneg hpn hD),mul_le_mul_of_nonneg_left hyv (mul_nonneg hpn hD),hCr]
  have hyEq : y=(N:ℝ)^(-(δ/24)) := by unfold y;congr 1;ring
  rw [hyEq] at hSupS hSupP
  unfold NumProfile
  dsimp only
  rw [hPow]
  exact ⟨hSupS,hSupP,hVar,hMean,hRep,hCrS,hCrP,hF η₅ hg5 5 (by norm_num),hF η₆ hg6 10 le_rfl⟩

end RepulsiveChaos.VariationAssembly

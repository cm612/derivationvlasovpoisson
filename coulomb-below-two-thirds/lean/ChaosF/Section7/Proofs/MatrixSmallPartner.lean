module
public import ChaosF.Section7.Proofs.StgPartner
public import ChaosF.Section7.Proofs.MatrixLightRows
public import ChaosF.Section7.Proofs.MatrixSumScales

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
set_option backward.isDefEq.respectTransparency false

theorem matrix_speed_bin {N : ℕ} (hN : 3≤N) (u : ℝ)
    (hu : scBf N/2≤u) (hu' : u≤4*Real.log N^2) :
    ∃ e : Fin (⌈2*(6:ℝ)*Real.log N⌉₊+1),
      scBf N/4*2^(e:ℕ)≤u ∧ u≤2*(scBf N/4*2^(e:ℕ)) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn₁ : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hn₃ : (3:ℝ)≤N := by exact_mod_cast hN
  have hb : 0<scBf N := Real.rpow_pos_of_pos hn _
  have hlog := tcl_log_ge_one N hN
  have hlo : scBf N/4≤u := by linarith
  have hup : u≤scBf N/4*(N:ℝ)^(6:ℝ) := by
    refine hu'.trans ?_
    have h1 := Real.log_le_self hn.le
    have h2 : Real.log N^2≤(N:ℝ)^2 := pow_le_pow_left₀ (by linarith) h1 2
    have h4 : (N:ℝ)^(-1:ℝ)≤scBf N := by
      unfold scBf powScale
      exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta])
    have h5 : (N:ℝ)^(-1:ℝ)*(N:ℝ)^(6:ℝ)=(N:ℝ)^5 := by
      rw [←Real.rpow_add hn,←Real.rpow_natCast (N:ℝ) 5]
      norm_num
    have h6 := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hn.le (6:ℝ))
    rw [h5] at h6
    have h7 : 16*(N:ℝ)^2≤(N:ℝ)^5 := by
      rw [show (N:ℝ)^5=N^3*N^2 by ring]
      exact mul_le_mul_of_nonneg_right ((show (16:ℝ)≤3^3 by norm_num).trans
        (pow_le_pow_left₀ (by norm_num) hn₃ 3)) (sq_nonneg _)
    linarith
  obtain ⟨e,he,he₁,he₂⟩ := tasm_dyadic N hN 6 (scBf N/4) u (by positivity) hlo hup
  exact ⟨⟨e,he⟩,he₁,he₂.trans_eq (by rw [pow_succ]; ring)⟩

set_option maxHeartbeats 700000 in
/-- The fine weight of all small direct partners is O_L(N Rdir)
uniformly in the actual radius, by the boundary count with min(y,z)≤z. -/
theorem matrix_small_partner_weight {N : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf κ z Λ C₀ C : ℝ) (m₀ : ℕ)
    (hF : F.Setup (L.I.from' back) P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hN : 3≤N) (hpad : scTau N≤pad/2) (hsm : 32*Cf*scTau N≤scBf N) (hlog : 10≤Real.log N)
    (hκ : 0≤κ) (hκρ : κ*scRho N≤scRf N) (hz : z∈Icc (F.E.ε N) (scRho N))
    (hC : 0≤C) (S S' O : Finset (Fin N)) (hSS : S⊆S') (hSO : ∀ i∈S,i∉O)
    (hCo : F.Coarse (L.I.from' back) Z 20 (C₀*logScale N^m₀) S')
    (hspeed : ∀ i∈S,‖(Z i).2‖≤logScale N^2)
    (hcount : ∀ y∈Icc (scRdir N) (scRf N),∀ u∈Icc (scBf N/4) (4*Real.log N^2),
      ∀ z∈Icc (F.E.ε N) (scRho N),∀ A : Finset (Fin 2→Fin N),
      (∀ a∈A,Function.Injective a ∧ (∀ i,a i∉O) ∧
        u≤spd F L back Z (a 0) (a 1) ∧ spd F L back Z (a 0) (a 1)≤2*u ∧
        L.I.pr F.E back (Z (a 0)) (Z (a 1))≤y ∧
        Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') (a 0) (a 1))→
      (∃ (Λ' : ℝ) (S' : Finset (Fin N)),F.Coarse (L.I.from' back) Z 20 Λ' S' ∧ ∀ a∈A,∀ i,a i∈S')→
      ∀ D : ℕ,(∀ v,(A.filter fun a=>∃ i,a i=v).card≤D)→
      (A.card:ℝ)≤C*(N:ℝ)^2*y*z*min y z*u^3*D) :
    ∑ i∈S,∑ j∈S.erase i,(if L.I.pr F.E back (Z i) (Z j)≤scRdir N then
      Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j else 0)≤
      (896*C*(2*(⌈C₀*logScale N^m₀⌉₊:ℝ)))*logScale N^7*(N*scRdir N) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn₁ : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hz₀ : 0<z := (Real.rpow_pos_of_pos hn _).trans_le hz.1
  have hR : 0<scRdir N := by rw [stg_scRdir_eq N hn]; positivity
  have hRle : scRdir N≤scRf N := by
    rw [scRdir]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hn.le _) (Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [eta]))
  have hb : 0<scBf N := Real.rpow_pos_of_pos hn _
  have hq : 0≤charge N := by unfold charge; positivity
  have hlog₀ : 0≤Real.log N := by linarith
  obtain ⟨hL₁,hlogL,_⟩ := tasm_logScale N hN
  let K : ℕ := ⌈2*(6:ℝ)*Real.log N⌉₊+1
  let u (e : Fin K) : ℝ := scBf N/4*2^(e:ℕ)
  have hu (e : Fin K) : scBf N/4≤u e := by
    unfold u
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have hu₀ (e : Fin K) : 0<u e := (by positivity : 0<scBf N/4).trans_le (hu e)
  let Good := fun i j=>L.I.pr F.E back (Z i) (Z j)≤scRdir N ∧
    Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j
  let A (e : Fin K) := Finset.univ.filter (fun a : Fin 2→Fin N=>
    Function.Injective a ∧ a 0∈S ∧ a 1∈S ∧ u e≤spd F L back Z (a 0) (a 1) ∧
    spd F L back Z (a 0) (a 1)≤2*u e ∧ Good (a 0) (a 1))
  have ha (e : Fin K) (a : Fin 2→Fin N) (ha : a∈A e) :
    Function.Injective a ∧ a 0∈S ∧ a 1∈S ∧ u e≤spd F L back Z (a 0) (a 1) ∧
    spd F L back Z (a 0) (a 1)≤2*u e ∧ Good (a 0) (a 1) := (Finset.mem_filter.mp ha).2
  have hsum := stg_pair_sum S Good
    (fun i j=>if L.I.pr F.E back (Z i) (Z j)≤scRdir N then Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j else 0)
    A (fun _=>charge N/z^2) (fun _=>div_nonneg hq (sq_nonneg _)) (by
      intro i hi j hj hne hg
      have hs := stg_pair_speed F L back Z P Bs T pad Cf cf κ z hF hpad hsm hlog _ _ i j
        (hspeed i hi) (hspeed j hj) hg.2 hN
      obtain ⟨e,he₁,he₂⟩ := matrix_speed_bin hN _ hs.1 hs.2.1
      refine ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,hi,hj,he₁,he₂,hg⟩,?_⟩
      · intro x y hxy
        fin_cases x <;> fin_cases y <;> first | rfl | exact absurd hxy hne | exact absurd hxy hne.symm
      · simp [Ww,hg.1,hg.2]) (by
      intro i hi j hj hne hg
      unfold Good at hg
      split_ifs with hr
      · unfold Ww
        rw [ite_eq_right (fun hf=>hg ⟨hr,hf⟩)]
      · rfl)
  let D : ℕ := 2*⌈C₀*logScale N^m₀⌉₊
  let M := 64*C*(D:ℝ)*logScale N^6*(N*scRdir N)
  have hM : 0≤M := by unfold M; positivity
  have hclass (e : Fin K) : charge N/z^2*((A e).card:ℝ)≤M := by
    rcases Finset.eq_empty_or_nonempty (A e) with he|⟨a,ha'⟩
    · simp [he,hM]
    obtain ⟨_,hi,hj,hu₁,_,hf⟩ := ha e a ha'
    have hu₄ := hu₁.trans (stg_pair_speed F L back Z P Bs T pad Cf cf κ z hF hpad hsm hlog _ _ _ _
      (hspeed _ hi) (hspeed _ hj) hf.2 hN).2.1
    have hcount' := hcount (scRdir N) ⟨le_rfl,hRle⟩ (u e) ⟨hu e,hu₄⟩ z hz (A e)
      (fun a ha' => by
        obtain ⟨hinj,hi,hj,hu₁,hu₂,hf⟩ := ha e a ha'
        refine ⟨hinj,?_,hu₁,hu₂,hf.1,hf.2⟩
        intro x
        fin_cases x
        · exact hSO _ hi
        · exact hSO _ hj)
      ⟨_,S',hCo,fun a ha' x=>by
        obtain ⟨_,hi,hj,_,_,_⟩ := ha e a ha'
        fin_cases x
        · exact hSS hi
        · exact hSS hj⟩ D
      (fun v=>stg_pair_degree F L back Z P Bs T pad Cf cf κ z Λ C₀ m₀ hF hL hκ hκρ hz.2 S S' hSS hCo
        (A e) (fun a ha'=>by obtain ⟨_,hi,hj,_,_,hf⟩ := ha e a ha'; exact ⟨hi,hj,hf.2⟩) v)
    have hcount'' : ((A e).card:ℝ)≤C*(N:ℝ)^2*scRdir N*z*z*(u e)^3*D := by
      refine hcount'.trans ?_
      gcongr
      exact min_le_right _ _
    have huL : u e≤4*logScale N^2 := hu₄.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog₀ hlogL _) (by norm_num))
    have hpow : (u e)^3≤64*logScale N^6 := by
      calc
        _≤(4*logScale N^2)^3 := pow_le_pow_left₀ (hu₀ e).le huL _
        _=_ := by ring
    refine (mul_le_mul_of_nonneg_left hcount'' (div_nonneg hq (sq_nonneg _))).trans ?_
    have hqN : charge N*(N:ℝ)=1 := by unfold charge; exact inv_mul_cancel₀ hn.ne'
    calc
      _=C*(D:ℝ)*(u e)^3*(N*scRdir N) := by
        unfold charge
        field_simp [hz₀.ne',hn.ne']
        <;> ring
      _≤M := by
        have H := mul_le_mul_of_nonneg_left hpow (show 0≤C*(D:ℝ)*(N*scRdir N) by positivity)
        unfold M
        nlinarith only [H]
  refine hsum.trans ?_
  calc
    _≤∑ _e : Fin K,M := Finset.sum_le_sum fun e _=>hclass e
    _=(K:ℝ)*M := by simp
    _≤_ := by
      have hk : (K:ℝ)≤14*logScale N := (tasm_dyadic_card N hN 6 (by norm_num)).trans (by linarith)
      exact (mul_le_mul_of_nonneg_right hk hM).trans_eq (by unfold M D; push_cast; ring)

end ChaosF.Proofs

module
public import ChaosF.Section7.Proofs.W1NearGeometry
public import ChaosF.Section7.Proofs.W1NearPastClass
public import ChaosF.Section7.Proofs.W1NearPastTail
public import ChaosF.Section7.Proofs.W1NearGrid

@[expose] public section
namespace ChaosF.Proofs
open Set Finset ChaosF.S6 ChaosF.S7 Classical

abbrev W1NearIndex (K : ℕ) := Fin (K+1) × Fin (K+1)

noncomputable def w1NearY (N K : ℕ) (e : W1NearIndex K) : ℝ :=
  min 2 (scRf N*2^(e.1:ℕ))
noncomputable def w1NearU (N K : ℕ) (e : W1NearIndex K) : ℝ :=
  let y := w1NearY N K e
  min (max (2*(scRf N/scTau N*2^(e.2:ℕ))) (y/scTau N))
      (max (4*y/scTau N) (16*logScale N^2+16))
noncomputable def w1NearV {N : ℕ} (F : Pred) (L : Restart N) (K : ℕ) (e : W1NearIndex K) : ℝ :=
  min (4*dPlus L.I.h N) (2*(F.E.ε N*2^(e.1:ℕ)))
noncomputable def w1NearW {N : ℕ} (F : Pred) (L : Restart N) (K : ℕ) (e : W1NearIndex K) : ℝ :=
  max (4*(F.E.ε N/L.I.h*2^(e.2:ℕ))) (w1NearV F L K e/L.I.h)

theorem w1_near_yu_valid {N K : ℕ} (e : W1NearIndex K) (hR : 0<scRf N)
    (hR2 : scRf N≤2) (hτ : 0<scTau N) :
    let y := w1NearY N K e
    let u := w1NearU N K e
    scRf N≤y ∧ y≤2 ∧ 0<u ∧ y≤scTau N*u ∧
    u≤max (4*y/scTau N) (16*logScale N^2+16) := by
  intro y u
  have hy : scRf N≤y := le_min hR2 (le_mul_of_one_le_right hR.le (one_le_pow₀ (by norm_num)))
  have hy0 : 0<y := hR.trans_le hy
  have hyu : y/scTau N≤u := by
    unfold u w1NearU
    refine le_min (le_max_right _ _) ((?_ : w1NearY N K e/scTau N≤4*w1NearY N K e/scTau N).trans (le_max_left _ _))
    exact div_le_div_of_nonneg_right (by change y≤4*y; linarith) hτ.le
  exact ⟨hy,min_le_left _ _,(div_pos hy0 hτ).trans_le hyu,
    by nlinarith only [(div_le_iff₀ hτ).mp hyu],min_le_right _ _⟩

theorem w1_near_vw_valid {N K : ℕ} (F : Pred) (L : Restart N) (e : W1NearIndex K)
    (hε : 0<F.E.ε N) (hh : 0<L.I.h) (hd : 0<dPlus L.I.h N) :
    let v := w1NearV F L K e
    let w := w1NearW F L K e
    0<v ∧ 0<w ∧ v≤4*dPlus L.I.h N ∧ v≤L.I.h*w := by
  intro v w
  have hv : 0<v := lt_min (by positivity) (by positivity)
  have hvw : v/L.I.h≤w := le_max_right _ _
  exact ⟨hv,(div_pos hv hh).trans_le hvw,min_le_left _ _,
    by nlinarith only [(div_le_iff₀ hh).mp hvw]⟩

/-- The clipped grid retains all witnesses, while its speed is at most
a logarithmic factor except for the necessary spatial traversal speed. -/
theorem w1_near_theta_class_cover {N K : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ)
    (hF : F.Setup (L.I.from' back) P Bs T pad Cf cf N)
    (hR : 0<scRf N) (hτ : 0<scTau N) (hsmall : Cf*scTau N^2≤1/16)
    (hτpad : scTau N≤pad/2) (hτ1 : scTau N≤1) (hCτ : Cf*scTau N≤1/4)
    (i k : Fin N) (hVi : ‖(Z i).2‖≤logScale N^2) (hVk : ‖(Z k).2‖≤logScale N^2)
    (hK : 2+4*logScale N^2+4*Cf*scTau N≤scRf N*2^K) :
    Tw F L back Z (Icc F.α F.θ) i k≤charge N*scTau N^2 ∨
      ∃ e : W1NearIndex K,
        let y := w1NearY N K e
        let u := w1NearU N K e
        w1NearPast F (L.I.from' back) F.α F.θ y u (Z i) (Z k) ∧
        Tw F L back Z (Icc F.α F.θ) i k≤512*min (charge N*scTau N/(y^2*u)) (charge N*scTau N^2/y^3) := by
  rcases w1_near_theta_geometry F L back Z P Bs T pad Cf cf hF hR hτ hsmall hτpad hτ1
    (logScale N^2) i k hVi hVk K hK with H|H
  · exact Or.inl H
  obtain ⟨a,b,ha,hb,hy,hy2,hyu,hu,⟨t,ht,hx,hv⟩,hT,hT'⟩ := H
  let e : W1NearIndex K := (⟨a,Nat.lt_succ_of_le ha⟩,⟨b,Nat.lt_succ_of_le hb⟩)
  let y := scRf N*2^a
  let U := max (2*(scRf N/scTau N*2^b)) (y/scTau N)
  have hy_eq : w1NearY N K e=y := min_eq_right hy2
  have hU_eq : w1NearU N K e=min U (max (4*y/scTau N) (16*logScale N^2+16)) := by
    unfold w1NearU U
    rw [hy_eq]
  have ht' : t∈Icc F.α (F.α+scTau N) := ⟨ht.1,by linarith [ht.2,hF.ok.length]⟩
  have hi := tasm_speed (L.I.from' back) P Bs T pad Cf cf hF (Z i) t ht' hτpad
  have hk := tasm_speed (L.I.from' back) P Bs T pad Cf cf hF (Z k) t ht' hτpad
  have hv' : ‖(F.rel (L.I.from' back) Z i k t).2‖≤16*logScale N^2+16 := by
    unfold Pred.rel Pred.path
    simp only [Prod.snd_sub]
    nlinarith only [norm_sub_le (F.E.φ t (L.I.from' back) (Z i)).2 (F.E.φ t (L.I.from' back) (Z k)).2,
      hi,hk,hVi,hVk,hCτ,sq_nonneg (logScale N)]
  have hU₀ : 0<min U (max (4*y/scTau N) (16*logScale N^2+16)) :=
    lt_min hu (lt_of_lt_of_le (by positivity : 0<16*logScale N^2+16) (le_max_right _ _))
  right
  refine ⟨e,?_⟩
  dsimp only
  rw [hy_eq,hU_eq]
  refine ⟨⟨t,ht,?_ ,?_⟩,?_⟩
  · exact hx
  · exact le_min hv (hv'.trans (le_max_right _ _))
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ)≤512)]
  apply le_min
  · calc
      _ ≤ 512*charge N*scTau N/(y^2*U) := hT
      _ ≤ 512*(charge N*scTau N/(y^2*min U (max (4*y/scTau N) (16*logScale N^2+16)))) := by
        rw [←mul_div_assoc,←mul_assoc]
        have hy0 : 0<y := hR.trans_le hy
        have hnum : 0≤512*charge N*scTau N := by unfold charge; positivity
        exact div_le_div_of_nonneg_left hnum (mul_pos (pow_pos hy0 _) hU₀)
          (mul_le_mul_of_nonneg_left (min_le_left U _) (sq_nonneg y))
  · have hq : 0≤charge N := by unfold charge; positivity
    have hy0 : 0<y := hR.trans_le hy
    exact hT'.trans (by
      have hnon : 0≤charge N*scTau N^2/y^3 := by positivity
      calc
        _ = 8*(charge N*scTau N^2/y^3) := by ring
        _ ≤ 512*(charge N*scTau N^2/y^3) := by nlinarith)


set_option maxHeartbeats 700000 in
/-- Every nonzero frozen near edge has a class with upper and lower
prices comparable. The fine partner is not involved in this class. -/
theorem w1_near_past_class_cover {N K : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (S₀ : Finset (Fin N)) (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ)
    (hF : F.Setup (L.I.from' back) P Bs T pad Cf cf N)
    (hε : 0<F.E.ε N) (hh : 0<L.I.h) (hh1 : L.I.h≤1) (hhτ : L.I.h≤scTau N)
    (hab : L.I.a≤L.I.b) (hlen : L.I.b-L.I.a≤L.I.h)
    (hα : F.α≤L.I.a) (hbτ : L.I.b≤F.α+scTau N)
    (hτ0 : 0≤scTau N) (hτpad : scTau N≤pad/2) (hCτ : Cf*scTau N≤1/4)
    (hCτ2 : Cf*scTau N^2≤1/2) (hK : 4*logScale N^2+2*dPlus L.I.h N≤F.E.ε N*2^K)
    (s : ℝ) (hs1 : F.α≤s) (hs2 : s≤L.I.a) (hs3 : L.I.b≤s+L.I.h) (hs4 : s+L.I.h≤F.α+scTau N)
    (i l : Fin N) (hVi : ‖(Z i).2‖≤logScale N^2) (hVl : ‖(Z l).2‖≤logScale N^2)
    (hnear : Ne F L back Z S₀ i l) :
    ∃ e : W1NearIndex K,
      let v := w1NearV F L K e
      let w := w1NearW F L K e
      w1NearPast F (L.I.from' back) s (s+L.I.h) v w (Z i) (Z l) ∧
      charge N/(v*w)≤bn F L back Z S₀ i l ∧
      bn F L back Z S₀ i l≤32*charge N/(v*w) := by
  obtain ⟨a,b,ha,hb,t,ht,hx,hv,hprice,hord,hvdp,hpr,hpu⟩ :=
    w1_near_past_cover P Bs T pad Cf cf F L back hF (logScale N^2) (dPlus L.I.h N) K (Z i) (Z l)
      hε hab hlen hh hh1 hα hbτ hhτ hτ0 hτpad hCτ hCτ2 hVi hVl (sq_nonneg _) hnear.2.2.2 hK s hs1 hs2 hs3 hs4
  let e : W1NearIndex K := (⟨a,Nat.lt_succ_of_le ha⟩,⟨b,Nat.lt_succ_of_le hb⟩)
  let v := 2*(F.E.ε N*2^a)
  let w := 4*(F.E.ε N/L.I.h*2^b)
  have hv0 : 0<v := by unfold v; positivity
  have hw0 : 0<w := by unfold w; positivity
  have hveq : w1NearV F L K e=v := min_eq_right (by change 2*(F.E.ε N*2^a)≤_; linarith)
  have horder : v/L.I.h≤w := by
    rw [div_le_iff₀ hh]
    unfold v w
    have h₁ : 4*(F.E.ε N/L.I.h*2^b)*L.I.h=4*(F.E.ε N*2^b) := by field_simp
    rw [h₁]
    linarith
  have hweq : w1NearW F L K e=w := by
    unfold w1NearW
    rw [hveq]
    exact max_eq_left horder
  refine ⟨e,?_⟩
  dsimp only
  rw [hveq,hweq]
  refine ⟨⟨t,ht,hx,hv⟩,?_ ,?_⟩
  · have hpr0 : 0<L.I.pr F.E back (Z i) (Z l) :=
      hε.trans_le (mkt_pr_facts L.I F.E back (Z i) (Z l) hab hε hh).1
    have hpu0 : 0<L.I.pu F.E back (Z i) (Z l) :=
      (div_pos hpr0 hh).trans_le (le_max_right _ _)
    have hprV : L.I.pr F.E back (Z i) (Z l)≤v := hpr.trans (by unfold v; linarith [show 0≤F.E.ε N*2^a by positivity])
    have hpuW : L.I.pu F.E back (Z i) (Z l)≤w := hpu.trans (by unfold w; linarith [show 0≤F.E.ε N/L.I.h*2^b by positivity])
    have hq0 : 0≤charge N := by unfold charge; positivity
    unfold bn
    rw [if_pos hnear]
    unfold Step.pb
    exact div_le_div_of_nonneg_left hq0 (mul_pos hpr0 hpu0) (mul_le_mul hprV hpuW hpu0.le hv0.le)
  · unfold bn
    rw [if_pos hnear]
    unfold Step.pb
    refine hprice.trans_eq ?_
    unfold v w
    ring

end ChaosF.Proofs

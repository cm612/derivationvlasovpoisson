module
public import ChaosF.Section5.Proofs.MidEndpointAlgebra
public import ChaosF.Section5.Proofs.CentralCubeRoot
public import ChaosF.Section5.Proofs.CentralDefectRoot
public import ChaosF.Section5.Proofs.CentralEdges

@[expose] public section
namespace ChaosF.Proofs
open S5 Set Finset Classical MeasureTheory

/-- The actual reference-only data needed by the deterministic
endpoint proof; no physical list has been selected yet. -/
def MidRefCert {N : ℕ} (χ : ℝ→ℝ) (Q : Piece) (I : Step N) (E : Env) (back : Bool)
    (w : Config N) (A Λ C' : ℝ) (m' : ℕ) (d : ℝ) : Prop :=
  let aa := coefA I E back (midRecv I E back) w
  let δ := (N:ℝ)^(-d)*(likelihoodScale N*scH N)
  ∃ D 𝒜 : Finset (Fin N),(D.card:ℝ)≤Λ*likelihoodScale N ∧
    (∀ i∈Dᶜ,∑ j∈Dᶜ.erase i,Q.I E N A I.b (w i) (w j)≤Λ*(1+Q.m N)) ∧
    ∀ S⊆Dᶜ,(Sᶜ.card:ℝ)≤C'*logScale N^m'*pPlus (scH N) N →
      (Q.Central N→CentralTests χ Q E A I.b w aa 𝒜 S Λ δ) ∧
      (¬Q.Central N→NoncentralTests Q E A I.b w aa S δ)

theorem mid_ref_geom {N : ℕ} (I I' : Step N)
    (ha : I.a=I'.a) (hb : I.b=I'.b) (hh : I.h=I'.h) (hd : I.d=I'.d)
    (χ : ℝ→ℝ) (Q : Piece) (E : Env) (back : Bool) (w : Config N) (A Λ C' : ℝ) (m' : ℕ) (d : ℝ)
    (h : MidRefCert χ Q I' E back w A Λ C' m' d) : MidRefCert χ Q I E back w A Λ C' m' d := by
  cases I; cases I'
  dsimp only at ha hb hh hd
  subst_vars
  exact h

theorem mid_cube_positive_input (Bs : ℕ→ℝ) (T pad Cf cf a A CM : ℝ) (ha : 0<a) (hA : 1≤A) :
    CentralCubePositiveInput Bs T pad Cf cf a A CM := by
  obtain ⟨Cp,hCp,mp,hp⟩ := linear_positive_test_proof Bs T pad Cf cf a A CM ha hA
  obtain ⟨dp,hdp,Np,hp'⟩ := hp 1 0
  refine ⟨Cp,hCp,mp,dp,hdp,Np,?_⟩
  intro E hE hET N hNN hN I hI ht back M hM Q hQ g hg
  obtain ⟨G,hG,hGw⟩ := hp' E hE hET N hNN hN I hI ht back M hM Q hQ g hg
  refine ⟨G,hG,?_⟩
  intro w hw
  obtain ⟨D,hD,hpos,hdiag,_⟩ := hGw w hw
  exact ⟨D,hD,hpos,hdiag⟩

theorem mid_nc_absorb (C d₀ : ℝ) (k : ℕ) (hC : 0≤C) (hd₀ : 0<d₀) :
    ∃ d : ℝ,0<d ∧ d≤d₀ ∧ ∃ N₀ : ℕ,∀ N≥N₀,2≤N→
      C*logScale N^k*((N:ℝ)^(-(eta/200))*(likelihoodScale N*scH N))+
        (N:ℝ)^(-d₀)*(likelihoodScale N*scH N)≤(N:ℝ)^(-d)*(likelihoodScale N*scH N) := by
  let d := min d₀ (eta/200)/2
  have hd : 0<d := div_pos (lt_min hd₀ (by norm_num [eta])) (by norm_num)
  have hd₁ : 2*d≤d₀ := by unfold d; linarith [min_le_left d₀ (eta/200)]
  have hd₂ : 2*d≤eta/200 := by unfold d; linarith [min_le_right d₀ (eta/200)]
  obtain ⟨Na,hNa⟩ := Filter.eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small (C+1) d 1 k hd one_pos)
  refine ⟨d,hd,by linarith,Na,?_⟩
  intro N hNN hN
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hl := mid_logScale_one_le N hN
  let p := likelihoodScale N*scH N
  have hp : 0≤p := by unfold p likelihoodScale scH powScale; positivity
  have h₁ : (N:ℝ)^(-d₀)≤(N:ℝ)^(-(2*d)) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have h₂ : (N:ℝ)^(-(eta/200))≤(N:ℝ)^(-(2*d)) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hA : (C+1)*logScale N^k*(N:ℝ)^(-d)≤1 := by simpa only [logScale,mul_assoc,neg_mul] using hNa N hNN
  calc
    _ ≤ C*logScale N^k*((N:ℝ)^(-(2*d))*p)+(N:ℝ)^(-(2*d))*p :=
      add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂ hp) (by positivity)) (mul_le_mul_of_nonneg_right h₁ hp)
    _ ≤ (C+1)*logScale N^k*(N:ℝ)^(-(2*d))*p := by
      have h := mul_le_mul_of_nonneg_right (one_le_pow₀ hl (n:=k)) (show 0≤(N:ℝ)^(-(2*d))*p by positivity)
      nlinarith only [h]
    _ = ((C+1)*logScale N^k*(N:ℝ)^(-d))*((N:ℝ)^(-d)*p) := by
      rw [show (N:ℝ)^(-(2*d))=(N:ℝ)^(-d)*(N:ℝ)^(-d) from by rw [←Real.rpow_add hn]; congr 1; ring]
      ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hA

end ChaosF.Proofs

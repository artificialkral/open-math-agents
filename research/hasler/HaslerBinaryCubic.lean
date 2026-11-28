import HaslerEisensteinCube

namespace HaslerBinaryCubic

def N (a b : ℕ) : ℕ := a^2+b^2-a*b

theorem norm_add (a b : ℕ) : N a b + a*b=a^2+b^2 := by
  unfold N
  apply Nat.sub_add_cancel
  rcases le_total a b with h|h
  · nlinarith [Nat.mul_le_mul_right b h]
  · nlinarith [Nat.mul_le_mul_right a h]

theorem factor (a b : ℕ) : (a+b)*N a b=a^3+b^3 := by
  have h := norm_add a b
  nlinarith [congrArg (fun x : ℕ ↦ (a+b)*x) h]

theorem dvd_cube_sum (a b : ℕ) : N a b ∣ a^3+b^3 :=
  factor a b ▸ dvd_mul_left _ _

theorem residue {a b : ℕ} (ha : a%6=4) (hb : b%6=1) : N a b%6=1 := by
  have h := congrArg (·%6) (norm_add a b)
  change (N a b+a*b)%6=(a^2+b^2)%6 at h
  rw [Nat.add_mod (N a b),Nat.add_mod (a^2),Nat.mul_mod a b,Nat.pow_mod a,Nat.pow_mod b,ha,hb] at h
  omega

theorem positive {a b : ℕ} (ha : a%6=4) (hb : b%6=1) : 0<N a b := by
  have h := residue ha hb
  omega

theorem coprime_six {a b : ℕ} (ha : a%6=4) (hb : b%6=1) : (N a b).Coprime 6 := by
  change (N a b).gcd 6=1
  rw [Nat.gcd_comm,Nat.gcd_rec, residue ha hb]
  decide

theorem prime_split {a b q : ℕ} (hab : a.Coprime b) (ha : a%6=4) (hb : b%6=1)
    (hq : q.Prime) (hd : q∣N a b) : 3∣q-1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hzero : (N a b : ZMod q)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hs := congrArg (fun x : ℕ ↦ (x : ZMod q)) (norm_add a b)
  push_cast at hs
  rw [hzero,zero_add] at hs
  have hB : (b:ZMod q) ≠ 0 := by
    intro h
    have hA : (a:ZMod q)=0 := by rw [h] at hs; simpa using hs.symm
    have hdq := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp hA) ((ZMod.natCast_eq_zero_iff _ _).mp h)
    exact hq.not_dvd_one (hab.gcd_eq_one ▸ hdq)
  have h3 : (3:ZMod q) ≠ 0 := by
    intro hz
    have hq3 : q∣3 := (ZMod.natCast_eq_zero_iff 3 q).mp hz
    have he : q=3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hq3
    have hn := coprime_six ha hb
    have hi := Nat.dvd_gcd hd (he ▸ (by decide : 3∣6))
    exact hq.not_dvd_one (hn.gcd_eq_one ▸ hi)
  let z := -(a:ZMod q)/(b:ZMod q)
  have hpoly : z^2+z+1=0 := by
    dsimp [z]
    field_simp
    linear_combination -hs
  have hcube : z^3=1 := by linear_combination (z-1)*hpoly
  have hne : z≠1 := by
    rintro hz
    apply h3
    linear_combination (norm := ring_nf) hpoly - (z+2)*hz
  have hord : orderOf z=3 := (orderOf_eq_prime_iff (x:=z)).mpr ⟨hcube,hne⟩
  have hz : z≠0 := by rintro hh; simp [hh] at hcube
  exact hord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hz)

open NumberField IsCyclotomicExtension HaslerEisensteinCube
local instance : IsCyclotomicExtension {3} ℚ K := by
  let : NeZero ((3 : ℕ) : ℚ) := ⟨by norm_num⟩
  exact CyclotomicField.isCyclotomicExtension (n := 3) (K := ℚ)

/-- The binary form is the norm of this Eisenstein integer. -/
theorem eisenstein_dvd (a b : ℕ) : (a:𝓞 K)+(b:𝓞 K)*eta ∣ (N a b:𝓞 K) := by
  refine ⟨(a:𝓞 K)+(b:𝓞 K)*eta^2,?_⟩
  have hN := congrArg (fun n : ℕ ↦ (n:𝓞 K)) (norm_add a b)
  push_cast at hN
  have h2 : eta^2+eta+1=0 := Rat.Three.eta_sq_add_eta_add_one (zeta_spec 3 ℚ K)
  have h3 : eta^3=1 := (zeta_spec 3 ℚ K).toInteger_cube_eq_one
  linear_combination hN - (a:𝓞 K)*b*h2 - (b:𝓞 K)^2*h3

/-- These residues forbid a representative simultaneously real modulo
three and equal to one modulo two, up to any Eisenstein unit. -/
theorem no_normalized {a b : ℕ} (ha : a%6=4) (hb : b%6=1)
    (u : (𝓞 K)ˣ) (β : 𝓞 K) (h : (a:𝓞 K)+(b:𝓞 K)*eta=(u:𝓞 K)*β)
    (h2 : (2:𝓞 K)∣β-1) (h3 : ∃ n:ℤ,(3:𝓞 K)∣β-(n:𝓞 K)) : False := by
  have hA : (a:𝓞 K)=6*(↑(a/6):𝓞 K)+4 := by exact_mod_cast (show a=6*(a/6)+4 by omega)
  have hB : (b:𝓞 K)=6*(↑(b/6):𝓞 K)+1 := by exact_mod_cast (show b=6*(b/6)+1 by omega)
  let γ : 𝓞 K := -(↑(a/6):𝓞 K)-(↑(b/6):𝓞 K)*eta
  have hmove : (4:𝓞 K)+eta=(a:𝓞 K)+(b:𝓞 K)*eta+6*γ := by
    dsimp [γ]
    linear_combination -hA-eta*hB
  let δ := (↑(u⁻¹):𝓞 K)*γ
  have hu : (u:𝓞 K)*δ=γ := by simp [δ,←mul_assoc]
  apply no_normalized_factorization 4 (by decide) (by decide) u (β+6*δ) _ _ _
  · change (4:𝓞 K)+eta=_
    rw [hmove,h]
    linear_combination -6*hu
  · have hd : (2:𝓞 K)∣6*δ := ⟨3*δ,by ring⟩
    convert dvd_add h2 hd using 1; ring
  · obtain ⟨n,hn⟩ := h3
    have hd : (3:𝓞 K)∣6*δ := ⟨2*δ,by ring⟩
    exact ⟨n,by convert dvd_add hn hd using 1; ring⟩

#print axioms eisenstein_dvd
#print axioms no_normalized
#print axioms prime_split
#print axioms dvd_cube_sum
end HaslerBinaryCubic
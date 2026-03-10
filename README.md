free c, c_od_gs, c_dri_gs, c_drj_gs: channel.
free c_gs_od, c_gs_dri, c_gs_drj: channel.
free sk_od, sk_dri, sk_drj: bitstring [private].
free id_od, id_dri, id_drj, id_gs: bitstring.
free n1, n2, n3: bitstring [private].
free n1star, n2star, n3star: bitstring [private].

fun h(bitstring): bitstring.
fun xor(bitstring, bitstring): bitstring.

event UserStart(bitstring).
event UserAuth(bitstring).

query attacker(sk_od).
query attacker(sk_dri).
query attacker(sk_drj).
query id:bitstring; inj-event(UserAuth(id)) ==> inj-event(UserStart(id)).

let processODRegistration =
  new n1: bitstring;
  let hid_od = h(xor(id_od, n1)) in
  out(c, (hid_od, id_od)).

let processDRiRegistration =
  new n2: bitstring;
  let hid_dri = h(xor(id_dri, n2)) in
  out(c, (hid_dri, id_dri)).

let processDRjRegistration =
  new n3: bitstring;
  let hid_drj = h(xor(id_drj, n3)) in
  out(c, (hid_drj, id_drj)).

let processODStep1 =
  new n1star: bitstring;
  event UserStart(id_od);
  let a_od = xor(h(xor(h(xor(id_od, n1)), id_od)), n1star) in
  let a_i = xor(h(xor(h(xor(id_dri, n2)), id_dri)), n2star) in
  let a_j = xor(h(xor(h(xor(id_drj, n3)), id_drj)), n3star) in
  let b1 = xor(xor(a_od, xor(a_i, a_j)), n1star) in
  out(c_od_gs, b1).

let processDRiStep1 =
  new n2star: bitstring;
  event UserStart(id_dri);
  let a_od = xor(h(xor(h(xor(id_od, n1)), id_od)), n1star) in
  let a_i = xor(h(xor(h(xor(id_dri, n2)), id_dri)), n2star) in
  let a_j = xor(h(xor(h(xor(id_drj, n3)), id_drj)), n3star) in
  let b2 = xor(xor(a_od, xor(a_i, a_j)), n2star) in
  out(c_dri_gs, b2).

let processDRjStep1 =
  new n3star: bitstring;
  event UserStart(id_drj);
  let a_od = xor(h(xor(h(xor(id_od, n1)), id_od)), n1star) in
  let a_i = xor(h(xor(h(xor(id_dri, n2)), id_dri)), n2star) in
  let a_j = xor(h(xor(h(xor(id_drj, n3)), id_drj)), n3star) in
  let b3 = xor(xor(a_od, xor(a_i, a_j)), n3star) in
  out(c_drj_gs, b3).

let processGSStep2 =
  in(c_od_gs, b1: bitstring);
  in(c_dri_gs, b2: bitstring);
  in(c_drj_gs, b3: bitstring);
  let a_od = xor(h(xor(h(xor(id_od, n1)), id_od)), n1star) in
  let a_i = xor(h(xor(h(xor(id_dri, n2)), id_dri)), n2star) in
  let a_j = xor(h(xor(h(xor(id_drj, n3)), id_drj)), n3star) in
  let n1star_recv = xor(b1, xor(a_od, xor(a_i, a_j))) in
  let n2star_recv = xor(b2, xor(a_od, xor(a_i, a_j))) in
  let n3star_recv = xor(b3, xor(a_od, xor(a_i, a_j))) in
  let c1 = xor(b1, xor(h(xor(h(xor(id_od, n1)), id_od)), n1star_recv)) in
  let c1star = xor(h(xor(a_od, xor(a_i, a_j))), n1star_recv) in
  let d1 = xor(b2, xor(h(xor(h(xor(id_dri, n2)), id_dri)), n2star_recv)) in
  let d1star = xor(h(xor(a_od, xor(a_i, a_j))), n2star_recv) in
  let e1 = xor(b3, xor(h(xor(h(xor(id_drj, n3)), id_drj)), n3star_recv)) in
  let e1star = xor(h(xor(a_od, xor(a_i, a_j))), n3star_recv) in
  out(c_gs_od, (c1, c1star, n1star_recv));
  out(c_gs_dri, (d1, d1star, n2star_recv));
  out(c_gs_drj, (e1, e1star, n3star_recv)).

let processODStep3 =
  in(c_gs_od, (c1: bitstring, c1star: bitstring, n1star_recv: bitstring));
  let a_od = xor(h(xor(h(xor(id_od, n1)), id_od)), n1star) in
  let a_i = xor(h(xor(h(xor(id_dri, n2)), id_dri)), n2star) in
  let a_j = xor(h(xor(h(xor(id_drj, n3)), id_drj)), n3star) in
  let n1star_verify = xor(c1star, h(xor(a_od, xor(a_i, a_j)))) in
  let b1_new = xor(h(xor(xor(h(xor(id_od, n1)), id_od), n1star_verify)), c1) in
  let b1star = xor(n1star_verify, h(xor(a_od, xor(a_i, a_j)))) in
  out(c_od_gs, (b1_new, b1star, n1star_verify)).

let processDRiStep3 =
  in(c_gs_dri, (d1: bitstring, d1star: bitstring, n2star_recv: bitstring));
  let a_od = xor(h(xor(h(xor(id_od, n1)), id_od)), n1star) in
  let a_i = xor(h(xor(h(xor(id_dri, n2)), id_dri)), n2star) in
  let a_j = xor(h(xor(h(xor(id_drj, n3)), id_drj)), n3star) in
  let n2star_verify = xor(d1star, h(xor(a_od, xor(a_i, a_j)))) in
  let b2_new = xor(h(xor(xor(h(xor(id_dri, n2)), id_dri), n2star_verify)), d1) in
  let b2star = xor(n2star_verify, h(xor(a_od, xor(a_i, a_j)))) in
  out(c_dri_gs, (b2_new, b2star, n2star_verify)).

let processDRjStep3 =
  in(c_gs_drj, (e1: bitstring, e1star: bitstring, n3star_recv: bitstring));
  let a_od = xor(h(xor(h(xor(id_od, n1)), id_od)), n1star) in
  let a_i = xor(h(xor(h(xor(id_dri, n2)), id_dri)), n2star) in
  let a_j = xor(h(xor(h(xor(id_drj, n3)), id_drj)), n3star) in
  let n3star_verify = xor(e1star, h(xor(a_od, xor(a_i, a_j)))) in
  let b3_new = xor(h(xor(xor(h(xor(id_drj, n3)), id_drj), n3star_verify)), e1) in
  let b3star = xor(n3star_verify, h(xor(a_od, xor(a_i, a_j)))) in
  out(c_drj_gs, (b3_new, b3star, n3star_verify)).

let processGSStep4 =
  in(c_od_gs, (b1_new: bitstring, b1star: bitstring, n1star_verify: bitstring));
  in(c_dri_gs, (b2_new: bitstring, b2star: bitstring, n2star_verify: bitstring));
  in(c_drj_gs, (b3_new: bitstring, b3star: bitstring, n3star_verify: bitstring));
  let a_od = xor(h(xor(h(xor(id_od, n1)), id_od)), n1star) in
  let a_i = xor(h(xor(h(xor(id_dri, n2)), id_dri)), n2star) in
  let a_j = xor(h(xor(h(xor(id_drj, n3)), id_drj)), n3star) in
  let n1star_final = xor(xor(a_od, xor(a_i, a_j)), b1star) in
  let n2star_final = xor(xor(a_od, xor(a_i, a_j)), b2star) in
  let n3star_final = xor(xor(a_od, xor(a_i, a_j)), b3star) in
  let f1 = xor(b1star, h(xor(a_od, xor(a_i, a_j)))) in
  let f2 = xor(b2star, h(xor(a_od, xor(a_i, a_j)))) in
  let f3 = xor(b3star, h(xor(a_od, xor(a_i, a_j)))) in
  let sk = h(xor(n1star_final, xor(n2star_final, n3star_final))) in
  event UserAuth(id_od);
  event UserAuth(id_dri);
  event UserAuth(id_drj);
  out(c_gs_od, (f1, n1star_final));
  out(c_gs_dri, (f2, n2star_final));
  out(c_gs_drj, (f3, n3star_final)).

let processODStep5 =
  in(c_gs_od, (f1: bitstring, n1star_final: bitstring));
  let a_od = xor(h(xor(h(xor(id_od, n1)), id_od)), n1star) in
  let a_i = xor(h(xor(h(xor(id_dri, n2)), id_dri)), n2star) in
  let a_j = xor(h(xor(h(xor(id_drj, n3)), id_drj)), n3star) in
  let b1star_final = xor(f1, h(xor(a_od, xor(a_i, a_j)))) in
  let sk_od = h(xor(n1star_final, xor(n2star, n3star))) in
  0.

let processDRiStep5 =
  in(c_gs_dri, (f2: bitstring, n2star_final: bitstring));
  let a_od = xor(h(xor(h(xor(id_od, n1)), id_od)), n1star) in
  let a_i = xor(h(xor(h(xor(id_dri, n2)), id_dri)), n2star) in
  let a_j = xor(h(xor(h(xor(id_drj, n3)), id_drj)), n3star) in
  let b2star_final = xor(f2, h(xor(a_od, xor(a_i, a_j)))) in
  let sk_dri = h(xor(n1star, xor(n2star_final, n3star))) in
  0.

let processDRjStep5 =
  in(c_gs_drj, (f3: bitstring, n3star_final: bitstring));
  let a_od = xor(h(xor(h(xor(id_od, n1)), id_od)), n1star) in
  let a_i = xor(h(xor(h(xor(id_dri, n2)), id_dri)), n2star) in
  let a_j = xor(h(xor(h(xor(id_drj, n3)), id_drj)), n3star) in
  let b3star_final = xor(f3, h(xor(a_od, xor(a_i, a_j)))) in
  let sk_drj = h(xor(n1star, xor(n2star, n3star_final))) in
  0.

process
  new id_od: bitstring;
  new id_dri: bitstring;
  new id_drj: bitstring;
  new id_gs: bitstring;
  
  (
    (processODRegistration | processDRiRegistration | processDRjRegistration) |
    (
      processODStep1 | processDRiStep1 | processDRjStep1 | 
      processGSStep2 | processODStep3 | processDRiStep3 | 
      processDRjStep3 | processGSStep4 | processODStep5 | 
      processDRiStep5 | processDRjStep5
    )
  )

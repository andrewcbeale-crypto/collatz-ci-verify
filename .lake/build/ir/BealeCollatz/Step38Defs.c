// Lean compiler output
// Module: BealeCollatz.Step38Defs
// Imports: public import Init
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
LEAN_EXPORT lean_object* lp_beale_x2dcollatz___private_BealeCollatz_Step38Defs_0__BealeCollatz_Step38_nu2Fast_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_beale_x2dcollatz_BealeCollatz_Step38_checkSingleLift(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_Step38_verifyClassStep38Exit___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_beale_x2dcollatz___private_BealeCollatz_Step38Defs_0__BealeCollatz_Step38_nu2Fast_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_Step38_cumNu2Comp(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_Step38_nu2Fast___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_Step38_syracuseOddComp___boxed(lean_object*);
LEAN_EXPORT uint8_t lp_beale_x2dcollatz_BealeCollatz_Step38_verifyClassStep38Exit(lean_object*);
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_Step38_syracuseIterComp(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_Step38_cumNu2Comp___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_beale_x2dcollatz_BealeCollatz_Step38_verifyRange(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_beale_x2dcollatz___private_BealeCollatz_Step38Defs_0__BealeCollatz_Step38_nu2Fast_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_Step38_checkSingleLift___boxed(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_Step38_nu2Fast(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_Step38_verifyRange___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_beale_x2dcollatz___private_BealeCollatz_Step38Defs_0__BealeCollatz_Step38_nu2Fast_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_Step38_syracuseOddComp(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_Step38_nu2Fast(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; uint8_t x_4; 
x_3 = lean_unsigned_to_nat(0u);
x_4 = lean_nat_dec_eq(x_1, x_3);
if (x_4 == 1)
{
return x_3;
}
else
{
lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; uint8_t x_9; 
x_5 = lean_unsigned_to_nat(1u);
x_6 = lean_nat_sub(x_1, x_5);
x_7 = lean_unsigned_to_nat(65536u);
x_8 = lean_nat_mod(x_2, x_7);
x_9 = lean_nat_dec_eq(x_8, x_3);
lean_dec(x_8);
if (x_9 == 0)
{
lean_object* x_10; lean_object* x_11; uint8_t x_12; 
x_10 = lean_unsigned_to_nat(256u);
x_11 = lean_nat_mod(x_2, x_10);
x_12 = lean_nat_dec_eq(x_11, x_3);
lean_dec(x_11);
if (x_12 == 0)
{
lean_object* x_13; lean_object* x_14; uint8_t x_15; 
x_13 = lean_unsigned_to_nat(16u);
x_14 = lean_nat_mod(x_2, x_13);
x_15 = lean_nat_dec_eq(x_14, x_3);
lean_dec(x_14);
if (x_15 == 0)
{
lean_object* x_16; lean_object* x_17; uint8_t x_18; 
x_16 = lean_unsigned_to_nat(4u);
x_17 = lean_nat_mod(x_2, x_16);
x_18 = lean_nat_dec_eq(x_17, x_3);
lean_dec(x_17);
if (x_18 == 0)
{
lean_object* x_19; lean_object* x_20; uint8_t x_21; 
x_19 = lean_unsigned_to_nat(2u);
x_20 = lean_nat_mod(x_2, x_19);
x_21 = lean_nat_dec_eq(x_20, x_3);
lean_dec(x_20);
if (x_21 == 0)
{
lean_dec(x_6);
return x_3;
}
else
{
lean_object* x_22; lean_object* x_23; lean_object* x_24; 
x_22 = lean_nat_shiftr(x_2, x_5);
x_23 = lp_beale_x2dcollatz_BealeCollatz_Step38_nu2Fast(x_6, x_22);
lean_dec(x_22);
lean_dec(x_6);
x_24 = lean_nat_add(x_5, x_23);
lean_dec(x_23);
return x_24;
}
}
else
{
lean_object* x_25; lean_object* x_26; lean_object* x_27; lean_object* x_28; 
x_25 = lean_unsigned_to_nat(2u);
x_26 = lean_nat_shiftr(x_2, x_25);
x_27 = lp_beale_x2dcollatz_BealeCollatz_Step38_nu2Fast(x_6, x_26);
lean_dec(x_26);
lean_dec(x_6);
x_28 = lean_nat_add(x_25, x_27);
lean_dec(x_27);
return x_28;
}
}
else
{
lean_object* x_29; lean_object* x_30; lean_object* x_31; lean_object* x_32; 
x_29 = lean_unsigned_to_nat(4u);
x_30 = lean_nat_shiftr(x_2, x_29);
x_31 = lp_beale_x2dcollatz_BealeCollatz_Step38_nu2Fast(x_6, x_30);
lean_dec(x_30);
lean_dec(x_6);
x_32 = lean_nat_add(x_29, x_31);
lean_dec(x_31);
return x_32;
}
}
else
{
lean_object* x_33; lean_object* x_34; lean_object* x_35; lean_object* x_36; 
x_33 = lean_unsigned_to_nat(8u);
x_34 = lean_nat_shiftr(x_2, x_33);
x_35 = lp_beale_x2dcollatz_BealeCollatz_Step38_nu2Fast(x_6, x_34);
lean_dec(x_34);
lean_dec(x_6);
x_36 = lean_nat_add(x_33, x_35);
lean_dec(x_35);
return x_36;
}
}
else
{
lean_object* x_37; lean_object* x_38; lean_object* x_39; lean_object* x_40; 
x_37 = lean_unsigned_to_nat(16u);
x_38 = lean_nat_shiftr(x_2, x_37);
x_39 = lp_beale_x2dcollatz_BealeCollatz_Step38_nu2Fast(x_6, x_38);
lean_dec(x_38);
lean_dec(x_6);
x_40 = lean_nat_add(x_37, x_39);
lean_dec(x_39);
return x_40;
}
}
}
}
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_Step38_nu2Fast___boxed(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = lp_beale_x2dcollatz_BealeCollatz_Step38_nu2Fast(x_1, x_2);
lean_dec(x_2);
lean_dec(x_1);
return x_3;
}
}
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_Step38_syracuseOddComp(lean_object* x_1) {
_start:
{
lean_object* x_2; lean_object* x_3; lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; 
x_2 = lean_unsigned_to_nat(3u);
x_3 = lean_nat_mul(x_2, x_1);
x_4 = lean_unsigned_to_nat(1u);
x_5 = lean_nat_add(x_3, x_4);
lean_dec(x_3);
x_6 = lean_unsigned_to_nat(10u);
x_7 = lp_beale_x2dcollatz_BealeCollatz_Step38_nu2Fast(x_6, x_5);
x_8 = lean_nat_shiftr(x_5, x_7);
lean_dec(x_7);
lean_dec(x_5);
return x_8;
}
}
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_Step38_syracuseOddComp___boxed(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = lp_beale_x2dcollatz_BealeCollatz_Step38_syracuseOddComp(x_1);
lean_dec(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_Step38_syracuseIterComp(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; uint8_t x_4; 
x_3 = lean_unsigned_to_nat(0u);
x_4 = lean_nat_dec_eq(x_1, x_3);
if (x_4 == 1)
{
lean_dec(x_1);
return x_2;
}
else
{
lean_object* x_5; lean_object* x_6; lean_object* x_7; 
x_5 = lean_unsigned_to_nat(1u);
x_6 = lean_nat_sub(x_1, x_5);
lean_dec(x_1);
x_7 = lp_beale_x2dcollatz_BealeCollatz_Step38_syracuseOddComp(x_2);
lean_dec(x_2);
x_1 = x_6;
x_2 = x_7;
goto _start;
}
}
}
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_Step38_cumNu2Comp(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; uint8_t x_4; 
x_3 = lean_unsigned_to_nat(0u);
x_4 = lean_nat_dec_eq(x_2, x_3);
if (x_4 == 1)
{
lean_dec(x_1);
return x_3;
}
else
{
lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; lean_object* x_13; lean_object* x_14; 
x_5 = lean_unsigned_to_nat(1u);
x_6 = lean_nat_sub(x_2, x_5);
lean_inc(x_1);
x_7 = lp_beale_x2dcollatz_BealeCollatz_Step38_cumNu2Comp(x_1, x_6);
x_8 = lean_unsigned_to_nat(10u);
x_9 = lean_unsigned_to_nat(3u);
x_10 = lp_beale_x2dcollatz_BealeCollatz_Step38_syracuseIterComp(x_6, x_1);
x_11 = lean_nat_mul(x_9, x_10);
lean_dec(x_10);
x_12 = lean_nat_add(x_11, x_5);
lean_dec(x_11);
x_13 = lp_beale_x2dcollatz_BealeCollatz_Step38_nu2Fast(x_8, x_12);
lean_dec(x_12);
x_14 = lean_nat_add(x_7, x_13);
lean_dec(x_13);
lean_dec(x_7);
return x_14;
}
}
}
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_Step38_cumNu2Comp___boxed(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = lp_beale_x2dcollatz_BealeCollatz_Step38_cumNu2Comp(x_1, x_2);
lean_dec(x_2);
return x_3;
}
}
LEAN_EXPORT uint8_t lp_beale_x2dcollatz_BealeCollatz_Step38_checkSingleLift(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; uint8_t x_12; 
x_3 = lean_cstr_to_nat("144115188075855872");
x_4 = lean_nat_mul(x_2, x_3);
x_5 = lean_nat_add(x_1, x_4);
lean_dec(x_4);
x_6 = lean_unsigned_to_nat(38u);
lean_inc(x_5);
x_7 = lp_beale_x2dcollatz_BealeCollatz_Step38_syracuseIterComp(x_6, x_5);
x_8 = lean_unsigned_to_nat(19u);
x_9 = lp_beale_x2dcollatz_BealeCollatz_Step38_cumNu2Comp(x_5, x_6);
x_10 = lean_nat_add(x_8, x_9);
lean_dec(x_9);
x_11 = lean_unsigned_to_nat(68u);
x_12 = lean_nat_dec_le(x_10, x_11);
lean_dec(x_10);
if (x_12 == 0)
{
lean_dec(x_7);
return x_12;
}
else
{
lean_object* x_13; lean_object* x_14; lean_object* x_15; uint8_t x_16; 
x_13 = lean_unsigned_to_nat(524288u);
x_14 = lean_nat_mod(x_7, x_13);
lean_dec(x_7);
x_15 = lean_unsigned_to_nat(258207u);
x_16 = lean_nat_dec_eq(x_14, x_15);
if (x_16 == 0)
{
if (x_12 == 0)
{
lean_dec(x_14);
return x_12;
}
else
{
lean_object* x_17; uint8_t x_18; 
x_17 = lean_unsigned_to_nat(520351u);
x_18 = lean_nat_dec_eq(x_14, x_17);
if (x_18 == 0)
{
lean_object* x_19; uint8_t x_20; 
x_19 = lean_unsigned_to_nat(231583u);
x_20 = lean_nat_dec_eq(x_14, x_19);
lean_dec(x_14);
if (x_20 == 0)
{
return x_12;
}
else
{
return x_18;
}
}
else
{
lean_dec(x_14);
return x_16;
}
}
}
else
{
uint8_t x_21; 
lean_dec(x_14);
x_21 = 0;
return x_21;
}
}
}
}
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_Step38_checkSingleLift___boxed(lean_object* x_1, lean_object* x_2) {
_start:
{
uint8_t x_3; lean_object* x_4; 
x_3 = lp_beale_x2dcollatz_BealeCollatz_Step38_checkSingleLift(x_1, x_2);
lean_dec(x_2);
lean_dec(x_1);
x_4 = lean_box(x_3);
return x_4;
}
}
LEAN_EXPORT uint8_t lp_beale_x2dcollatz_BealeCollatz_Step38_verifyRange(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; uint8_t x_5; 
x_4 = lean_unsigned_to_nat(0u);
x_5 = lean_nat_dec_eq(x_2, x_4);
if (x_5 == 1)
{
lean_dec(x_3);
lean_dec(x_2);
return x_5;
}
else
{
uint8_t x_6; 
x_6 = lp_beale_x2dcollatz_BealeCollatz_Step38_checkSingleLift(x_1, x_3);
if (x_6 == 0)
{
lean_dec(x_3);
lean_dec(x_2);
return x_6;
}
else
{
lean_object* x_7; lean_object* x_8; lean_object* x_9; 
x_7 = lean_unsigned_to_nat(1u);
x_8 = lean_nat_sub(x_2, x_7);
lean_dec(x_2);
x_9 = lean_nat_add(x_3, x_7);
lean_dec(x_3);
x_2 = x_8;
x_3 = x_9;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_Step38_verifyRange___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
uint8_t x_4; lean_object* x_5; 
x_4 = lp_beale_x2dcollatz_BealeCollatz_Step38_verifyRange(x_1, x_2, x_3);
lean_dec(x_1);
x_5 = lean_box(x_4);
return x_5;
}
}
LEAN_EXPORT uint8_t lp_beale_x2dcollatz_BealeCollatz_Step38_verifyClassStep38Exit(lean_object* x_1) {
_start:
{
lean_object* x_2; lean_object* x_3; uint8_t x_4; 
x_2 = lean_unsigned_to_nat(2048u);
x_3 = lean_unsigned_to_nat(0u);
x_4 = lp_beale_x2dcollatz_BealeCollatz_Step38_verifyRange(x_1, x_2, x_3);
return x_4;
}
}
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_Step38_verifyClassStep38Exit___boxed(lean_object* x_1) {
_start:
{
uint8_t x_2; lean_object* x_3; 
x_2 = lp_beale_x2dcollatz_BealeCollatz_Step38_verifyClassStep38Exit(x_1);
lean_dec(x_1);
x_3 = lean_box(x_2);
return x_3;
}
}
LEAN_EXPORT lean_object* lp_beale_x2dcollatz___private_BealeCollatz_Step38Defs_0__BealeCollatz_Step38_nu2Fast_match__1_splitter___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; uint8_t x_6; 
x_5 = lean_unsigned_to_nat(0u);
x_6 = lean_nat_dec_eq(x_1, x_5);
if (x_6 == 1)
{
lean_object* x_7; 
lean_dec(x_4);
x_7 = lean_apply_1(x_3, x_2);
return x_7;
}
else
{
lean_object* x_8; lean_object* x_9; lean_object* x_10; 
lean_dec(x_3);
x_8 = lean_unsigned_to_nat(1u);
x_9 = lean_nat_sub(x_1, x_8);
x_10 = lean_apply_2(x_4, x_9, x_2);
return x_10;
}
}
}
LEAN_EXPORT lean_object* lp_beale_x2dcollatz___private_BealeCollatz_Step38Defs_0__BealeCollatz_Step38_nu2Fast_match__1_splitter___redArg___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = lp_beale_x2dcollatz___private_BealeCollatz_Step38Defs_0__BealeCollatz_Step38_nu2Fast_match__1_splitter___redArg(x_1, x_2, x_3, x_4);
lean_dec(x_1);
return x_5;
}
}
LEAN_EXPORT lean_object* lp_beale_x2dcollatz___private_BealeCollatz_Step38Defs_0__BealeCollatz_Step38_nu2Fast_match__1_splitter(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5) {
_start:
{
lean_object* x_6; 
x_6 = lp_beale_x2dcollatz___private_BealeCollatz_Step38Defs_0__BealeCollatz_Step38_nu2Fast_match__1_splitter___redArg(x_2, x_3, x_4, x_5);
return x_6;
}
}
LEAN_EXPORT lean_object* lp_beale_x2dcollatz___private_BealeCollatz_Step38Defs_0__BealeCollatz_Step38_nu2Fast_match__1_splitter___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5) {
_start:
{
lean_object* x_6; 
x_6 = lp_beale_x2dcollatz___private_BealeCollatz_Step38Defs_0__BealeCollatz_Step38_nu2Fast_match__1_splitter(x_1, x_2, x_3, x_4, x_5);
lean_dec(x_2);
return x_6;
}
}
lean_object* initialize_Init(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_beale_x2dcollatz_BealeCollatz_Step38Defs(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif

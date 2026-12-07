import SchurMidRows00
import SchurMidRows06
import SchurMidRows12
import SchurMidRows18
import SchurMidRows24
import SchurMidRows30
import SchurMidRows36
import SchurMidRows42
import SchurMidRows48
import SchurMidRows54
import SchurMidRows60
open BidiscBohr.Certificate.KernelMatrix
namespace BidiscBohr.SchurCert
private theorem mg {f : Nat → Bool} {n : Nat} (h : allUpTo f n=true) (e : f n=true) : allUpTo f (n+1)=true := Bool.and_eq_true_iff.2 ⟨h,e⟩
private theorem basea0 : allUpTo midBaseRow 0=true := rfl
private theorem basea1 : allUpTo midBaseRow 1=true := mg basea0 midFree00
private theorem basea2 : allUpTo midBaseRow 2=true := mg basea1 midFree01
private theorem basea3 : allUpTo midBaseRow 3=true := mg basea2 midFree02
private theorem basea4 : allUpTo midBaseRow 4=true := mg basea3 midFree03
private theorem basea5 : allUpTo midBaseRow 5=true := mg basea4 midFree04
private theorem basea6 : allUpTo midBaseRow 6=true := mg basea5 midFree05
private theorem basea7 : allUpTo midBaseRow 7=true := mg basea6 midFree06
private theorem basea8 : allUpTo midBaseRow 8=true := mg basea7 midFree07
private theorem basea9 : allUpTo midBaseRow 9=true := mg basea8 midFree08
private theorem basea10 : allUpTo midBaseRow 10=true := mg basea9 midFree09
private theorem basea11 : allUpTo midBaseRow 11=true := mg basea10 midFree10
private theorem basea12 : allUpTo midBaseRow 12=true := mg basea11 midFree11
private theorem basea13 : allUpTo midBaseRow 13=true := mg basea12 midFree12
private theorem basea14 : allUpTo midBaseRow 14=true := mg basea13 midFree13
private theorem basea15 : allUpTo midBaseRow 15=true := mg basea14 midFree14
private theorem basea16 : allUpTo midBaseRow 16=true := mg basea15 midFree15
private theorem basea17 : allUpTo midBaseRow 17=true := mg basea16 midFree16
private theorem basea18 : allUpTo midBaseRow 18=true := mg basea17 midFree17
private theorem basea19 : allUpTo midBaseRow 19=true := mg basea18 midFree18
private theorem basea20 : allUpTo midBaseRow 20=true := mg basea19 midFree19
private theorem basea21 : allUpTo midBaseRow 21=true := mg basea20 midFree20
private theorem basea22 : allUpTo midBaseRow 22=true := mg basea21 midFree21
private theorem basea23 : allUpTo midBaseRow 23=true := mg basea22 midFree22
private theorem basea24 : allUpTo midBaseRow 24=true := mg basea23 midFree23
private theorem basea25 : allUpTo midBaseRow 25=true := mg basea24 midFree24
private theorem basea26 : allUpTo midBaseRow 26=true := mg basea25 midFree25
private theorem basea27 : allUpTo midBaseRow 27=true := mg basea26 midFree26
private theorem basea28 : allUpTo midBaseRow 28=true := mg basea27 midFree27
private theorem basea29 : allUpTo midBaseRow 29=true := mg basea28 midFree28
private theorem basea30 : allUpTo midBaseRow 30=true := mg basea29 midFree29
private theorem basea31 : allUpTo midBaseRow 31=true := mg basea30 midFree30
private theorem basea32 : allUpTo midBaseRow 32=true := mg basea31 midFree31
private theorem basea33 : allUpTo midBaseRow 33=true := mg basea32 midFree32
private theorem basea34 : allUpTo midBaseRow 34=true := mg basea33 midFree33
private theorem basea35 : allUpTo midBaseRow 35=true := mg basea34 midFree34
private theorem basea36 : allUpTo midBaseRow 36=true := mg basea35 midFree35
private theorem basea37 : allUpTo midBaseRow 37=true := mg basea36 midFree36
private theorem basea38 : allUpTo midBaseRow 38=true := mg basea37 midFree37
private theorem basea39 : allUpTo midBaseRow 39=true := mg basea38 midFree38
private theorem basea40 : allUpTo midBaseRow 40=true := mg basea39 midFree39
private theorem basea41 : allUpTo midBaseRow 41=true := mg basea40 midFree40
private theorem basea42 : allUpTo midBaseRow 42=true := mg basea41 midFree41
private theorem basea43 : allUpTo midBaseRow 43=true := mg basea42 midFree42
private theorem basea44 : allUpTo midBaseRow 44=true := mg basea43 midFree43
private theorem basea45 : allUpTo midBaseRow 45=true := mg basea44 midFree44
private theorem basea46 : allUpTo midBaseRow 46=true := mg basea45 midFree45
private theorem basea47 : allUpTo midBaseRow 47=true := mg basea46 midFree46
private theorem basea48 : allUpTo midBaseRow 48=true := mg basea47 midFree47
private theorem basea49 : allUpTo midBaseRow 49=true := mg basea48 midFree48
private theorem basea50 : allUpTo midBaseRow 50=true := mg basea49 midFree49
private theorem basea51 : allUpTo midBaseRow 51=true := mg basea50 midFree50
private theorem basea52 : allUpTo midBaseRow 52=true := mg basea51 midFree51
private theorem basea53 : allUpTo midBaseRow 53=true := mg basea52 midFree52
private theorem basea54 : allUpTo midBaseRow 54=true := mg basea53 midFree53
private theorem basea55 : allUpTo midBaseRow 55=true := mg basea54 midFree54
private theorem basea56 : allUpTo midBaseRow 56=true := mg basea55 midFree55
private theorem basea57 : allUpTo midBaseRow 57=true := mg basea56 midFree56
private theorem basea58 : allUpTo midBaseRow 58=true := mg basea57 midFree57
private theorem basea59 : allUpTo midBaseRow 59=true := mg basea58 midFree58
private theorem basea60 : allUpTo midBaseRow 60=true := mg basea59 midFree59
private theorem basea61 : allUpTo midBaseRow 61=true := mg basea60 midFree60
private theorem basea62 : allUpTo midBaseRow 62=true := mg basea61 midFree61
private theorem basea63 : allUpTo midBaseRow 63=true := mg basea62 midFree62
private theorem basea64 : allUpTo midBaseRow 64=true := mg basea63 midFree63
private theorem basea65 : allUpTo midBaseRow 65=true := mg basea64 midFree64
private theorem basea66 : allUpTo midBaseRow 66=true := mg basea65 midFree65
private theorem m0a0 : allUpTo (midModeRow 0) 0=true := rfl
private theorem m0a1 : allUpTo (midModeRow 0) 1=true := mg m0a0 midActive0_00
private theorem m0a2 : allUpTo (midModeRow 0) 2=true := mg m0a1 midActive0_01
private theorem m0a3 : allUpTo (midModeRow 0) 3=true := mg m0a2 midActive0_02
private theorem m0a4 : allUpTo (midModeRow 0) 4=true := mg m0a3 midActive0_03
private theorem m0a5 : allUpTo (midModeRow 0) 5=true := mg m0a4 midActive0_04
private theorem m0a6 : allUpTo (midModeRow 0) 6=true := mg m0a5 midActive0_05
private theorem m0a7 : allUpTo (midModeRow 0) 7=true := mg m0a6 midActive0_06
private theorem m0a8 : allUpTo (midModeRow 0) 8=true := mg m0a7 midActive0_07
private theorem m0a9 : allUpTo (midModeRow 0) 9=true := mg m0a8 midActive0_08
private theorem m0a10 : allUpTo (midModeRow 0) 10=true := mg m0a9 midActive0_09
private theorem m0a11 : allUpTo (midModeRow 0) 11=true := mg m0a10 midActive0_10
private theorem m0a12 : allUpTo (midModeRow 0) 12=true := mg m0a11 midActive0_11
private theorem m0a13 : allUpTo (midModeRow 0) 13=true := mg m0a12 midActive0_12
private theorem m0a14 : allUpTo (midModeRow 0) 14=true := mg m0a13 midActive0_13
private theorem m0a15 : allUpTo (midModeRow 0) 15=true := mg m0a14 midActive0_14
private theorem m0a16 : allUpTo (midModeRow 0) 16=true := mg m0a15 midActive0_15
private theorem m0a17 : allUpTo (midModeRow 0) 17=true := mg m0a16 midActive0_16
private theorem m0a18 : allUpTo (midModeRow 0) 18=true := mg m0a17 midActive0_17
private theorem m0a19 : allUpTo (midModeRow 0) 19=true := mg m0a18 midActive0_18
private theorem m0a20 : allUpTo (midModeRow 0) 20=true := mg m0a19 midActive0_19
private theorem m0a21 : allUpTo (midModeRow 0) 21=true := mg m0a20 midActive0_20
private theorem m0a22 : allUpTo (midModeRow 0) 22=true := mg m0a21 midActive0_21
private theorem m0a23 : allUpTo (midModeRow 0) 23=true := mg m0a22 midActive0_22
private theorem m0a24 : allUpTo (midModeRow 0) 24=true := mg m0a23 midActive0_23
private theorem m0a25 : allUpTo (midModeRow 0) 25=true := mg m0a24 midActive0_24
private theorem m0a26 : allUpTo (midModeRow 0) 26=true := mg m0a25 midActive0_25
private theorem m0a27 : allUpTo (midModeRow 0) 27=true := mg m0a26 midActive0_26
private theorem m0a28 : allUpTo (midModeRow 0) 28=true := mg m0a27 midActive0_27
private theorem m0a29 : allUpTo (midModeRow 0) 29=true := mg m0a28 midActive0_28
private theorem m0a30 : allUpTo (midModeRow 0) 30=true := mg m0a29 midActive0_29
private theorem m0a31 : allUpTo (midModeRow 0) 31=true := mg m0a30 midActive0_30
private theorem m0a32 : allUpTo (midModeRow 0) 32=true := mg m0a31 midActive0_31
private theorem m0a33 : allUpTo (midModeRow 0) 33=true := mg m0a32 midActive0_32
private theorem m0a34 : allUpTo (midModeRow 0) 34=true := mg m0a33 midActive0_33
private theorem m0a35 : allUpTo (midModeRow 0) 35=true := mg m0a34 midActive0_34
private theorem m0a36 : allUpTo (midModeRow 0) 36=true := mg m0a35 midActive0_35
private theorem m0a37 : allUpTo (midModeRow 0) 37=true := mg m0a36 midActive0_36
private theorem m0a38 : allUpTo (midModeRow 0) 38=true := mg m0a37 midActive0_37
private theorem m0a39 : allUpTo (midModeRow 0) 39=true := mg m0a38 midActive0_38
private theorem m0a40 : allUpTo (midModeRow 0) 40=true := mg m0a39 midActive0_39
private theorem m0a41 : allUpTo (midModeRow 0) 41=true := mg m0a40 midActive0_40
private theorem m0a42 : allUpTo (midModeRow 0) 42=true := mg m0a41 midActive0_41
private theorem m0a43 : allUpTo (midModeRow 0) 43=true := mg m0a42 midActive0_42
private theorem m0a44 : allUpTo (midModeRow 0) 44=true := mg m0a43 midActive0_43
private theorem m0a45 : allUpTo (midModeRow 0) 45=true := mg m0a44 midActive0_44
private theorem m0a46 : allUpTo (midModeRow 0) 46=true := mg m0a45 midActive0_45
private theorem m0a47 : allUpTo (midModeRow 0) 47=true := mg m0a46 midActive0_46
private theorem m0a48 : allUpTo (midModeRow 0) 48=true := mg m0a47 midActive0_47
private theorem m0a49 : allUpTo (midModeRow 0) 49=true := mg m0a48 midActive0_48
private theorem m0a50 : allUpTo (midModeRow 0) 50=true := mg m0a49 midActive0_49
private theorem m0a51 : allUpTo (midModeRow 0) 51=true := mg m0a50 midActive0_50
private theorem m0a52 : allUpTo (midModeRow 0) 52=true := mg m0a51 midActive0_51
private theorem m0a53 : allUpTo (midModeRow 0) 53=true := mg m0a52 midActive0_52
private theorem m0a54 : allUpTo (midModeRow 0) 54=true := mg m0a53 midActive0_53
private theorem m0a55 : allUpTo (midModeRow 0) 55=true := mg m0a54 midActive0_54
private theorem m0a56 : allUpTo (midModeRow 0) 56=true := mg m0a55 midActive0_55
private theorem m0a57 : allUpTo (midModeRow 0) 57=true := mg m0a56 midActive0_56
private theorem m0a58 : allUpTo (midModeRow 0) 58=true := mg m0a57 midActive0_57
private theorem m0a59 : allUpTo (midModeRow 0) 59=true := mg m0a58 midActive0_58
private theorem m0a60 : allUpTo (midModeRow 0) 60=true := mg m0a59 midActive0_59
private theorem m0a61 : allUpTo (midModeRow 0) 61=true := mg m0a60 midActive0_60
private theorem m0a62 : allUpTo (midModeRow 0) 62=true := mg m0a61 midActive0_61
private theorem m0a63 : allUpTo (midModeRow 0) 63=true := mg m0a62 midActive0_62
private theorem m0a64 : allUpTo (midModeRow 0) 64=true := mg m0a63 midActive0_63
private theorem m0a65 : allUpTo (midModeRow 0) 65=true := mg m0a64 midActive0_64
private theorem m0a66 : allUpTo (midModeRow 0) 66=true := mg m0a65 midActive0_65
private theorem m1a0 : allUpTo (midModeRow 1) 0=true := rfl
private theorem m1a1 : allUpTo (midModeRow 1) 1=true := mg m1a0 midActive1_00
private theorem m1a2 : allUpTo (midModeRow 1) 2=true := mg m1a1 midActive1_01
private theorem m1a3 : allUpTo (midModeRow 1) 3=true := mg m1a2 midActive1_02
private theorem m1a4 : allUpTo (midModeRow 1) 4=true := mg m1a3 midActive1_03
private theorem m1a5 : allUpTo (midModeRow 1) 5=true := mg m1a4 midActive1_04
private theorem m1a6 : allUpTo (midModeRow 1) 6=true := mg m1a5 midActive1_05
private theorem m1a7 : allUpTo (midModeRow 1) 7=true := mg m1a6 midActive1_06
private theorem m1a8 : allUpTo (midModeRow 1) 8=true := mg m1a7 midActive1_07
private theorem m1a9 : allUpTo (midModeRow 1) 9=true := mg m1a8 midActive1_08
private theorem m1a10 : allUpTo (midModeRow 1) 10=true := mg m1a9 midActive1_09
private theorem m1a11 : allUpTo (midModeRow 1) 11=true := mg m1a10 midActive1_10
private theorem m1a12 : allUpTo (midModeRow 1) 12=true := mg m1a11 midActive1_11
private theorem m1a13 : allUpTo (midModeRow 1) 13=true := mg m1a12 midActive1_12
private theorem m1a14 : allUpTo (midModeRow 1) 14=true := mg m1a13 midActive1_13
private theorem m1a15 : allUpTo (midModeRow 1) 15=true := mg m1a14 midActive1_14
private theorem m1a16 : allUpTo (midModeRow 1) 16=true := mg m1a15 midActive1_15
private theorem m1a17 : allUpTo (midModeRow 1) 17=true := mg m1a16 midActive1_16
private theorem m1a18 : allUpTo (midModeRow 1) 18=true := mg m1a17 midActive1_17
private theorem m1a19 : allUpTo (midModeRow 1) 19=true := mg m1a18 midActive1_18
private theorem m1a20 : allUpTo (midModeRow 1) 20=true := mg m1a19 midActive1_19
private theorem m1a21 : allUpTo (midModeRow 1) 21=true := mg m1a20 midActive1_20
private theorem m1a22 : allUpTo (midModeRow 1) 22=true := mg m1a21 midActive1_21
private theorem m1a23 : allUpTo (midModeRow 1) 23=true := mg m1a22 midActive1_22
private theorem m1a24 : allUpTo (midModeRow 1) 24=true := mg m1a23 midActive1_23
private theorem m1a25 : allUpTo (midModeRow 1) 25=true := mg m1a24 midActive1_24
private theorem m1a26 : allUpTo (midModeRow 1) 26=true := mg m1a25 midActive1_25
private theorem m1a27 : allUpTo (midModeRow 1) 27=true := mg m1a26 midActive1_26
private theorem m1a28 : allUpTo (midModeRow 1) 28=true := mg m1a27 midActive1_27
private theorem m1a29 : allUpTo (midModeRow 1) 29=true := mg m1a28 midActive1_28
private theorem m1a30 : allUpTo (midModeRow 1) 30=true := mg m1a29 midActive1_29
private theorem m1a31 : allUpTo (midModeRow 1) 31=true := mg m1a30 midActive1_30
private theorem m1a32 : allUpTo (midModeRow 1) 32=true := mg m1a31 midActive1_31
private theorem m1a33 : allUpTo (midModeRow 1) 33=true := mg m1a32 midActive1_32
private theorem m1a34 : allUpTo (midModeRow 1) 34=true := mg m1a33 midActive1_33
private theorem m1a35 : allUpTo (midModeRow 1) 35=true := mg m1a34 midActive1_34
private theorem m1a36 : allUpTo (midModeRow 1) 36=true := mg m1a35 midActive1_35
private theorem m1a37 : allUpTo (midModeRow 1) 37=true := mg m1a36 midActive1_36
private theorem m1a38 : allUpTo (midModeRow 1) 38=true := mg m1a37 midActive1_37
private theorem m1a39 : allUpTo (midModeRow 1) 39=true := mg m1a38 midActive1_38
private theorem m1a40 : allUpTo (midModeRow 1) 40=true := mg m1a39 midActive1_39
private theorem m1a41 : allUpTo (midModeRow 1) 41=true := mg m1a40 midActive1_40
private theorem m1a42 : allUpTo (midModeRow 1) 42=true := mg m1a41 midActive1_41
private theorem m1a43 : allUpTo (midModeRow 1) 43=true := mg m1a42 midActive1_42
private theorem m1a44 : allUpTo (midModeRow 1) 44=true := mg m1a43 midActive1_43
private theorem m1a45 : allUpTo (midModeRow 1) 45=true := mg m1a44 midActive1_44
private theorem m1a46 : allUpTo (midModeRow 1) 46=true := mg m1a45 midActive1_45
private theorem m1a47 : allUpTo (midModeRow 1) 47=true := mg m1a46 midActive1_46
private theorem m1a48 : allUpTo (midModeRow 1) 48=true := mg m1a47 midActive1_47
private theorem m1a49 : allUpTo (midModeRow 1) 49=true := mg m1a48 midActive1_48
private theorem m1a50 : allUpTo (midModeRow 1) 50=true := mg m1a49 midActive1_49
private theorem m1a51 : allUpTo (midModeRow 1) 51=true := mg m1a50 midActive1_50
private theorem m1a52 : allUpTo (midModeRow 1) 52=true := mg m1a51 midActive1_51
private theorem m1a53 : allUpTo (midModeRow 1) 53=true := mg m1a52 midActive1_52
private theorem m1a54 : allUpTo (midModeRow 1) 54=true := mg m1a53 midActive1_53
private theorem m1a55 : allUpTo (midModeRow 1) 55=true := mg m1a54 midActive1_54
private theorem m1a56 : allUpTo (midModeRow 1) 56=true := mg m1a55 midActive1_55
private theorem m1a57 : allUpTo (midModeRow 1) 57=true := mg m1a56 midActive1_56
private theorem m1a58 : allUpTo (midModeRow 1) 58=true := mg m1a57 midActive1_57
private theorem m1a59 : allUpTo (midModeRow 1) 59=true := mg m1a58 midActive1_58
private theorem m1a60 : allUpTo (midModeRow 1) 60=true := mg m1a59 midActive1_59
private theorem m1a61 : allUpTo (midModeRow 1) 61=true := mg m1a60 midActive1_60
private theorem m1a62 : allUpTo (midModeRow 1) 62=true := mg m1a61 midActive1_61
private theorem m1a63 : allUpTo (midModeRow 1) 63=true := mg m1a62 midActive1_62
private theorem m1a64 : allUpTo (midModeRow 1) 64=true := mg m1a63 midActive1_63
private theorem m1a65 : allUpTo (midModeRow 1) 65=true := mg m1a64 midActive1_64
private theorem m1a66 : allUpTo (midModeRow 1) 66=true := mg m1a65 midActive1_65
private theorem m2a0 : allUpTo (midModeRow 2) 0=true := rfl
private theorem m2a1 : allUpTo (midModeRow 2) 1=true := mg m2a0 midActive2_00
private theorem m2a2 : allUpTo (midModeRow 2) 2=true := mg m2a1 midActive2_01
private theorem m2a3 : allUpTo (midModeRow 2) 3=true := mg m2a2 midActive2_02
private theorem m2a4 : allUpTo (midModeRow 2) 4=true := mg m2a3 midActive2_03
private theorem m2a5 : allUpTo (midModeRow 2) 5=true := mg m2a4 midActive2_04
private theorem m2a6 : allUpTo (midModeRow 2) 6=true := mg m2a5 midActive2_05
private theorem m2a7 : allUpTo (midModeRow 2) 7=true := mg m2a6 midActive2_06
private theorem m2a8 : allUpTo (midModeRow 2) 8=true := mg m2a7 midActive2_07
private theorem m2a9 : allUpTo (midModeRow 2) 9=true := mg m2a8 midActive2_08
private theorem m2a10 : allUpTo (midModeRow 2) 10=true := mg m2a9 midActive2_09
private theorem m2a11 : allUpTo (midModeRow 2) 11=true := mg m2a10 midActive2_10
private theorem m2a12 : allUpTo (midModeRow 2) 12=true := mg m2a11 midActive2_11
private theorem m2a13 : allUpTo (midModeRow 2) 13=true := mg m2a12 midActive2_12
private theorem m2a14 : allUpTo (midModeRow 2) 14=true := mg m2a13 midActive2_13
private theorem m2a15 : allUpTo (midModeRow 2) 15=true := mg m2a14 midActive2_14
private theorem m2a16 : allUpTo (midModeRow 2) 16=true := mg m2a15 midActive2_15
private theorem m2a17 : allUpTo (midModeRow 2) 17=true := mg m2a16 midActive2_16
private theorem m2a18 : allUpTo (midModeRow 2) 18=true := mg m2a17 midActive2_17
private theorem m2a19 : allUpTo (midModeRow 2) 19=true := mg m2a18 midActive2_18
private theorem m2a20 : allUpTo (midModeRow 2) 20=true := mg m2a19 midActive2_19
private theorem m2a21 : allUpTo (midModeRow 2) 21=true := mg m2a20 midActive2_20
private theorem m2a22 : allUpTo (midModeRow 2) 22=true := mg m2a21 midActive2_21
private theorem m2a23 : allUpTo (midModeRow 2) 23=true := mg m2a22 midActive2_22
private theorem m2a24 : allUpTo (midModeRow 2) 24=true := mg m2a23 midActive2_23
private theorem m2a25 : allUpTo (midModeRow 2) 25=true := mg m2a24 midActive2_24
private theorem m2a26 : allUpTo (midModeRow 2) 26=true := mg m2a25 midActive2_25
private theorem m2a27 : allUpTo (midModeRow 2) 27=true := mg m2a26 midActive2_26
private theorem m2a28 : allUpTo (midModeRow 2) 28=true := mg m2a27 midActive2_27
private theorem m2a29 : allUpTo (midModeRow 2) 29=true := mg m2a28 midActive2_28
private theorem m2a30 : allUpTo (midModeRow 2) 30=true := mg m2a29 midActive2_29
private theorem m2a31 : allUpTo (midModeRow 2) 31=true := mg m2a30 midActive2_30
private theorem m2a32 : allUpTo (midModeRow 2) 32=true := mg m2a31 midActive2_31
private theorem m2a33 : allUpTo (midModeRow 2) 33=true := mg m2a32 midActive2_32
private theorem m2a34 : allUpTo (midModeRow 2) 34=true := mg m2a33 midActive2_33
private theorem m2a35 : allUpTo (midModeRow 2) 35=true := mg m2a34 midActive2_34
private theorem m2a36 : allUpTo (midModeRow 2) 36=true := mg m2a35 midActive2_35
private theorem m2a37 : allUpTo (midModeRow 2) 37=true := mg m2a36 midActive2_36
private theorem m2a38 : allUpTo (midModeRow 2) 38=true := mg m2a37 midActive2_37
private theorem m2a39 : allUpTo (midModeRow 2) 39=true := mg m2a38 midActive2_38
private theorem m2a40 : allUpTo (midModeRow 2) 40=true := mg m2a39 midActive2_39
private theorem m2a41 : allUpTo (midModeRow 2) 41=true := mg m2a40 midActive2_40
private theorem m2a42 : allUpTo (midModeRow 2) 42=true := mg m2a41 midActive2_41
private theorem m2a43 : allUpTo (midModeRow 2) 43=true := mg m2a42 midActive2_42
private theorem m2a44 : allUpTo (midModeRow 2) 44=true := mg m2a43 midActive2_43
private theorem m2a45 : allUpTo (midModeRow 2) 45=true := mg m2a44 midActive2_44
private theorem m2a46 : allUpTo (midModeRow 2) 46=true := mg m2a45 midActive2_45
private theorem m2a47 : allUpTo (midModeRow 2) 47=true := mg m2a46 midActive2_46
private theorem m2a48 : allUpTo (midModeRow 2) 48=true := mg m2a47 midActive2_47
private theorem m2a49 : allUpTo (midModeRow 2) 49=true := mg m2a48 midActive2_48
private theorem m2a50 : allUpTo (midModeRow 2) 50=true := mg m2a49 midActive2_49
private theorem m2a51 : allUpTo (midModeRow 2) 51=true := mg m2a50 midActive2_50
private theorem m2a52 : allUpTo (midModeRow 2) 52=true := mg m2a51 midActive2_51
private theorem m2a53 : allUpTo (midModeRow 2) 53=true := mg m2a52 midActive2_52
private theorem m2a54 : allUpTo (midModeRow 2) 54=true := mg m2a53 midActive2_53
private theorem m2a55 : allUpTo (midModeRow 2) 55=true := mg m2a54 midActive2_54
private theorem m2a56 : allUpTo (midModeRow 2) 56=true := mg m2a55 midActive2_55
private theorem m2a57 : allUpTo (midModeRow 2) 57=true := mg m2a56 midActive2_56
private theorem m2a58 : allUpTo (midModeRow 2) 58=true := mg m2a57 midActive2_57
private theorem m2a59 : allUpTo (midModeRow 2) 59=true := mg m2a58 midActive2_58
private theorem m2a60 : allUpTo (midModeRow 2) 60=true := mg m2a59 midActive2_59
private theorem m2a61 : allUpTo (midModeRow 2) 61=true := mg m2a60 midActive2_60
private theorem m2a62 : allUpTo (midModeRow 2) 62=true := mg m2a61 midActive2_61
private theorem m2a63 : allUpTo (midModeRow 2) 63=true := mg m2a62 midActive2_62
private theorem m2a64 : allUpTo (midModeRow 2) 64=true := mg m2a63 midActive2_63
private theorem m2a65 : allUpTo (midModeRow 2) 65=true := mg m2a64 midActive2_64
private theorem m2a66 : allUpTo (midModeRow 2) 66=true := mg m2a65 midActive2_65
private theorem m3a0 : allUpTo (midModeRow 3) 0=true := rfl
private theorem m3a1 : allUpTo (midModeRow 3) 1=true := mg m3a0 midActive3_00
private theorem m3a2 : allUpTo (midModeRow 3) 2=true := mg m3a1 midActive3_01
private theorem m3a3 : allUpTo (midModeRow 3) 3=true := mg m3a2 midActive3_02
private theorem m3a4 : allUpTo (midModeRow 3) 4=true := mg m3a3 midActive3_03
private theorem m3a5 : allUpTo (midModeRow 3) 5=true := mg m3a4 midActive3_04
private theorem m3a6 : allUpTo (midModeRow 3) 6=true := mg m3a5 midActive3_05
private theorem m3a7 : allUpTo (midModeRow 3) 7=true := mg m3a6 midActive3_06
private theorem m3a8 : allUpTo (midModeRow 3) 8=true := mg m3a7 midActive3_07
private theorem m3a9 : allUpTo (midModeRow 3) 9=true := mg m3a8 midActive3_08
private theorem m3a10 : allUpTo (midModeRow 3) 10=true := mg m3a9 midActive3_09
private theorem m3a11 : allUpTo (midModeRow 3) 11=true := mg m3a10 midActive3_10
private theorem m3a12 : allUpTo (midModeRow 3) 12=true := mg m3a11 midActive3_11
private theorem m3a13 : allUpTo (midModeRow 3) 13=true := mg m3a12 midActive3_12
private theorem m3a14 : allUpTo (midModeRow 3) 14=true := mg m3a13 midActive3_13
private theorem m3a15 : allUpTo (midModeRow 3) 15=true := mg m3a14 midActive3_14
private theorem m3a16 : allUpTo (midModeRow 3) 16=true := mg m3a15 midActive3_15
private theorem m3a17 : allUpTo (midModeRow 3) 17=true := mg m3a16 midActive3_16
private theorem m3a18 : allUpTo (midModeRow 3) 18=true := mg m3a17 midActive3_17
private theorem m3a19 : allUpTo (midModeRow 3) 19=true := mg m3a18 midActive3_18
private theorem m3a20 : allUpTo (midModeRow 3) 20=true := mg m3a19 midActive3_19
private theorem m3a21 : allUpTo (midModeRow 3) 21=true := mg m3a20 midActive3_20
private theorem m3a22 : allUpTo (midModeRow 3) 22=true := mg m3a21 midActive3_21
private theorem m3a23 : allUpTo (midModeRow 3) 23=true := mg m3a22 midActive3_22
private theorem m3a24 : allUpTo (midModeRow 3) 24=true := mg m3a23 midActive3_23
private theorem m3a25 : allUpTo (midModeRow 3) 25=true := mg m3a24 midActive3_24
private theorem m3a26 : allUpTo (midModeRow 3) 26=true := mg m3a25 midActive3_25
private theorem m3a27 : allUpTo (midModeRow 3) 27=true := mg m3a26 midActive3_26
private theorem m3a28 : allUpTo (midModeRow 3) 28=true := mg m3a27 midActive3_27
private theorem m3a29 : allUpTo (midModeRow 3) 29=true := mg m3a28 midActive3_28
private theorem m3a30 : allUpTo (midModeRow 3) 30=true := mg m3a29 midActive3_29
private theorem m3a31 : allUpTo (midModeRow 3) 31=true := mg m3a30 midActive3_30
private theorem m3a32 : allUpTo (midModeRow 3) 32=true := mg m3a31 midActive3_31
private theorem m3a33 : allUpTo (midModeRow 3) 33=true := mg m3a32 midActive3_32
private theorem m3a34 : allUpTo (midModeRow 3) 34=true := mg m3a33 midActive3_33
private theorem m3a35 : allUpTo (midModeRow 3) 35=true := mg m3a34 midActive3_34
private theorem m3a36 : allUpTo (midModeRow 3) 36=true := mg m3a35 midActive3_35
private theorem m3a37 : allUpTo (midModeRow 3) 37=true := mg m3a36 midActive3_36
private theorem m3a38 : allUpTo (midModeRow 3) 38=true := mg m3a37 midActive3_37
private theorem m3a39 : allUpTo (midModeRow 3) 39=true := mg m3a38 midActive3_38
private theorem m3a40 : allUpTo (midModeRow 3) 40=true := mg m3a39 midActive3_39
private theorem m3a41 : allUpTo (midModeRow 3) 41=true := mg m3a40 midActive3_40
private theorem m3a42 : allUpTo (midModeRow 3) 42=true := mg m3a41 midActive3_41
private theorem m3a43 : allUpTo (midModeRow 3) 43=true := mg m3a42 midActive3_42
private theorem m3a44 : allUpTo (midModeRow 3) 44=true := mg m3a43 midActive3_43
private theorem m3a45 : allUpTo (midModeRow 3) 45=true := mg m3a44 midActive3_44
private theorem m3a46 : allUpTo (midModeRow 3) 46=true := mg m3a45 midActive3_45
private theorem m3a47 : allUpTo (midModeRow 3) 47=true := mg m3a46 midActive3_46
private theorem m3a48 : allUpTo (midModeRow 3) 48=true := mg m3a47 midActive3_47
private theorem m3a49 : allUpTo (midModeRow 3) 49=true := mg m3a48 midActive3_48
private theorem m3a50 : allUpTo (midModeRow 3) 50=true := mg m3a49 midActive3_49
private theorem m3a51 : allUpTo (midModeRow 3) 51=true := mg m3a50 midActive3_50
private theorem m3a52 : allUpTo (midModeRow 3) 52=true := mg m3a51 midActive3_51
private theorem m3a53 : allUpTo (midModeRow 3) 53=true := mg m3a52 midActive3_52
private theorem m3a54 : allUpTo (midModeRow 3) 54=true := mg m3a53 midActive3_53
private theorem m3a55 : allUpTo (midModeRow 3) 55=true := mg m3a54 midActive3_54
private theorem m3a56 : allUpTo (midModeRow 3) 56=true := mg m3a55 midActive3_55
private theorem m3a57 : allUpTo (midModeRow 3) 57=true := mg m3a56 midActive3_56
private theorem m3a58 : allUpTo (midModeRow 3) 58=true := mg m3a57 midActive3_57
private theorem m3a59 : allUpTo (midModeRow 3) 59=true := mg m3a58 midActive3_58
private theorem m3a60 : allUpTo (midModeRow 3) 60=true := mg m3a59 midActive3_59
private theorem m3a61 : allUpTo (midModeRow 3) 61=true := mg m3a60 midActive3_60
private theorem m3a62 : allUpTo (midModeRow 3) 62=true := mg m3a61 midActive3_61
private theorem m3a63 : allUpTo (midModeRow 3) 63=true := mg m3a62 midActive3_62
private theorem m3a64 : allUpTo (midModeRow 3) 64=true := mg m3a63 midActive3_63
private theorem m3a65 : allUpTo (midModeRow 3) 65=true := mg m3a64 midActive3_64
private theorem m3a66 : allUpTo (midModeRow 3) 66=true := mg m3a65 midActive3_65
private theorem m4a0 : allUpTo (midModeRow 4) 0=true := rfl
private theorem m4a1 : allUpTo (midModeRow 4) 1=true := mg m4a0 midActive4_00
private theorem m4a2 : allUpTo (midModeRow 4) 2=true := mg m4a1 midActive4_01
private theorem m4a3 : allUpTo (midModeRow 4) 3=true := mg m4a2 midActive4_02
private theorem m4a4 : allUpTo (midModeRow 4) 4=true := mg m4a3 midActive4_03
private theorem m4a5 : allUpTo (midModeRow 4) 5=true := mg m4a4 midActive4_04
private theorem m4a6 : allUpTo (midModeRow 4) 6=true := mg m4a5 midActive4_05
private theorem m4a7 : allUpTo (midModeRow 4) 7=true := mg m4a6 midActive4_06
private theorem m4a8 : allUpTo (midModeRow 4) 8=true := mg m4a7 midActive4_07
private theorem m4a9 : allUpTo (midModeRow 4) 9=true := mg m4a8 midActive4_08
private theorem m4a10 : allUpTo (midModeRow 4) 10=true := mg m4a9 midActive4_09
private theorem m4a11 : allUpTo (midModeRow 4) 11=true := mg m4a10 midActive4_10
private theorem m4a12 : allUpTo (midModeRow 4) 12=true := mg m4a11 midActive4_11
private theorem m4a13 : allUpTo (midModeRow 4) 13=true := mg m4a12 midActive4_12
private theorem m4a14 : allUpTo (midModeRow 4) 14=true := mg m4a13 midActive4_13
private theorem m4a15 : allUpTo (midModeRow 4) 15=true := mg m4a14 midActive4_14
private theorem m4a16 : allUpTo (midModeRow 4) 16=true := mg m4a15 midActive4_15
private theorem m4a17 : allUpTo (midModeRow 4) 17=true := mg m4a16 midActive4_16
private theorem m4a18 : allUpTo (midModeRow 4) 18=true := mg m4a17 midActive4_17
private theorem m4a19 : allUpTo (midModeRow 4) 19=true := mg m4a18 midActive4_18
private theorem m4a20 : allUpTo (midModeRow 4) 20=true := mg m4a19 midActive4_19
private theorem m4a21 : allUpTo (midModeRow 4) 21=true := mg m4a20 midActive4_20
private theorem m4a22 : allUpTo (midModeRow 4) 22=true := mg m4a21 midActive4_21
private theorem m4a23 : allUpTo (midModeRow 4) 23=true := mg m4a22 midActive4_22
private theorem m4a24 : allUpTo (midModeRow 4) 24=true := mg m4a23 midActive4_23
private theorem m4a25 : allUpTo (midModeRow 4) 25=true := mg m4a24 midActive4_24
private theorem m4a26 : allUpTo (midModeRow 4) 26=true := mg m4a25 midActive4_25
private theorem m4a27 : allUpTo (midModeRow 4) 27=true := mg m4a26 midActive4_26
private theorem m4a28 : allUpTo (midModeRow 4) 28=true := mg m4a27 midActive4_27
private theorem m4a29 : allUpTo (midModeRow 4) 29=true := mg m4a28 midActive4_28
private theorem m4a30 : allUpTo (midModeRow 4) 30=true := mg m4a29 midActive4_29
private theorem m4a31 : allUpTo (midModeRow 4) 31=true := mg m4a30 midActive4_30
private theorem m4a32 : allUpTo (midModeRow 4) 32=true := mg m4a31 midActive4_31
private theorem m4a33 : allUpTo (midModeRow 4) 33=true := mg m4a32 midActive4_32
private theorem m4a34 : allUpTo (midModeRow 4) 34=true := mg m4a33 midActive4_33
private theorem m4a35 : allUpTo (midModeRow 4) 35=true := mg m4a34 midActive4_34
private theorem m4a36 : allUpTo (midModeRow 4) 36=true := mg m4a35 midActive4_35
private theorem m4a37 : allUpTo (midModeRow 4) 37=true := mg m4a36 midActive4_36
private theorem m4a38 : allUpTo (midModeRow 4) 38=true := mg m4a37 midActive4_37
private theorem m4a39 : allUpTo (midModeRow 4) 39=true := mg m4a38 midActive4_38
private theorem m4a40 : allUpTo (midModeRow 4) 40=true := mg m4a39 midActive4_39
private theorem m4a41 : allUpTo (midModeRow 4) 41=true := mg m4a40 midActive4_40
private theorem m4a42 : allUpTo (midModeRow 4) 42=true := mg m4a41 midActive4_41
private theorem m4a43 : allUpTo (midModeRow 4) 43=true := mg m4a42 midActive4_42
private theorem m4a44 : allUpTo (midModeRow 4) 44=true := mg m4a43 midActive4_43
private theorem m4a45 : allUpTo (midModeRow 4) 45=true := mg m4a44 midActive4_44
private theorem m4a46 : allUpTo (midModeRow 4) 46=true := mg m4a45 midActive4_45
private theorem m4a47 : allUpTo (midModeRow 4) 47=true := mg m4a46 midActive4_46
private theorem m4a48 : allUpTo (midModeRow 4) 48=true := mg m4a47 midActive4_47
private theorem m4a49 : allUpTo (midModeRow 4) 49=true := mg m4a48 midActive4_48
private theorem m4a50 : allUpTo (midModeRow 4) 50=true := mg m4a49 midActive4_49
private theorem m4a51 : allUpTo (midModeRow 4) 51=true := mg m4a50 midActive4_50
private theorem m4a52 : allUpTo (midModeRow 4) 52=true := mg m4a51 midActive4_51
private theorem m4a53 : allUpTo (midModeRow 4) 53=true := mg m4a52 midActive4_52
private theorem m4a54 : allUpTo (midModeRow 4) 54=true := mg m4a53 midActive4_53
private theorem m4a55 : allUpTo (midModeRow 4) 55=true := mg m4a54 midActive4_54
private theorem m4a56 : allUpTo (midModeRow 4) 56=true := mg m4a55 midActive4_55
private theorem m4a57 : allUpTo (midModeRow 4) 57=true := mg m4a56 midActive4_56
private theorem m4a58 : allUpTo (midModeRow 4) 58=true := mg m4a57 midActive4_57
private theorem m4a59 : allUpTo (midModeRow 4) 59=true := mg m4a58 midActive4_58
private theorem m4a60 : allUpTo (midModeRow 4) 60=true := mg m4a59 midActive4_59
private theorem m4a61 : allUpTo (midModeRow 4) 61=true := mg m4a60 midActive4_60
private theorem m4a62 : allUpTo (midModeRow 4) 62=true := mg m4a61 midActive4_61
private theorem m4a63 : allUpTo (midModeRow 4) 63=true := mg m4a62 midActive4_62
private theorem m4a64 : allUpTo (midModeRow 4) 64=true := mg m4a63 midActive4_63
private theorem m4a65 : allUpTo (midModeRow 4) 65=true := mg m4a64 midActive4_64
private theorem m4a66 : allUpTo (midModeRow 4) 66=true := mg m4a65 midActive4_65
private theorem m5a0 : allUpTo (midModeRow 5) 0=true := rfl
private theorem m5a1 : allUpTo (midModeRow 5) 1=true := mg m5a0 midActive5_00
private theorem m5a2 : allUpTo (midModeRow 5) 2=true := mg m5a1 midActive5_01
private theorem m5a3 : allUpTo (midModeRow 5) 3=true := mg m5a2 midActive5_02
private theorem m5a4 : allUpTo (midModeRow 5) 4=true := mg m5a3 midActive5_03
private theorem m5a5 : allUpTo (midModeRow 5) 5=true := mg m5a4 midActive5_04
private theorem m5a6 : allUpTo (midModeRow 5) 6=true := mg m5a5 midActive5_05
private theorem m5a7 : allUpTo (midModeRow 5) 7=true := mg m5a6 midActive5_06
private theorem m5a8 : allUpTo (midModeRow 5) 8=true := mg m5a7 midActive5_07
private theorem m5a9 : allUpTo (midModeRow 5) 9=true := mg m5a8 midActive5_08
private theorem m5a10 : allUpTo (midModeRow 5) 10=true := mg m5a9 midActive5_09
private theorem m5a11 : allUpTo (midModeRow 5) 11=true := mg m5a10 midActive5_10
private theorem m5a12 : allUpTo (midModeRow 5) 12=true := mg m5a11 midActive5_11
private theorem m5a13 : allUpTo (midModeRow 5) 13=true := mg m5a12 midActive5_12
private theorem m5a14 : allUpTo (midModeRow 5) 14=true := mg m5a13 midActive5_13
private theorem m5a15 : allUpTo (midModeRow 5) 15=true := mg m5a14 midActive5_14
private theorem m5a16 : allUpTo (midModeRow 5) 16=true := mg m5a15 midActive5_15
private theorem m5a17 : allUpTo (midModeRow 5) 17=true := mg m5a16 midActive5_16
private theorem m5a18 : allUpTo (midModeRow 5) 18=true := mg m5a17 midActive5_17
private theorem m5a19 : allUpTo (midModeRow 5) 19=true := mg m5a18 midActive5_18
private theorem m5a20 : allUpTo (midModeRow 5) 20=true := mg m5a19 midActive5_19
private theorem m5a21 : allUpTo (midModeRow 5) 21=true := mg m5a20 midActive5_20
private theorem m5a22 : allUpTo (midModeRow 5) 22=true := mg m5a21 midActive5_21
private theorem m5a23 : allUpTo (midModeRow 5) 23=true := mg m5a22 midActive5_22
private theorem m5a24 : allUpTo (midModeRow 5) 24=true := mg m5a23 midActive5_23
private theorem m5a25 : allUpTo (midModeRow 5) 25=true := mg m5a24 midActive5_24
private theorem m5a26 : allUpTo (midModeRow 5) 26=true := mg m5a25 midActive5_25
private theorem m5a27 : allUpTo (midModeRow 5) 27=true := mg m5a26 midActive5_26
private theorem m5a28 : allUpTo (midModeRow 5) 28=true := mg m5a27 midActive5_27
private theorem m5a29 : allUpTo (midModeRow 5) 29=true := mg m5a28 midActive5_28
private theorem m5a30 : allUpTo (midModeRow 5) 30=true := mg m5a29 midActive5_29
private theorem m5a31 : allUpTo (midModeRow 5) 31=true := mg m5a30 midActive5_30
private theorem m5a32 : allUpTo (midModeRow 5) 32=true := mg m5a31 midActive5_31
private theorem m5a33 : allUpTo (midModeRow 5) 33=true := mg m5a32 midActive5_32
private theorem m5a34 : allUpTo (midModeRow 5) 34=true := mg m5a33 midActive5_33
private theorem m5a35 : allUpTo (midModeRow 5) 35=true := mg m5a34 midActive5_34
private theorem m5a36 : allUpTo (midModeRow 5) 36=true := mg m5a35 midActive5_35
private theorem m5a37 : allUpTo (midModeRow 5) 37=true := mg m5a36 midActive5_36
private theorem m5a38 : allUpTo (midModeRow 5) 38=true := mg m5a37 midActive5_37
private theorem m5a39 : allUpTo (midModeRow 5) 39=true := mg m5a38 midActive5_38
private theorem m5a40 : allUpTo (midModeRow 5) 40=true := mg m5a39 midActive5_39
private theorem m5a41 : allUpTo (midModeRow 5) 41=true := mg m5a40 midActive5_40
private theorem m5a42 : allUpTo (midModeRow 5) 42=true := mg m5a41 midActive5_41
private theorem m5a43 : allUpTo (midModeRow 5) 43=true := mg m5a42 midActive5_42
private theorem m5a44 : allUpTo (midModeRow 5) 44=true := mg m5a43 midActive5_43
private theorem m5a45 : allUpTo (midModeRow 5) 45=true := mg m5a44 midActive5_44
private theorem m5a46 : allUpTo (midModeRow 5) 46=true := mg m5a45 midActive5_45
private theorem m5a47 : allUpTo (midModeRow 5) 47=true := mg m5a46 midActive5_46
private theorem m5a48 : allUpTo (midModeRow 5) 48=true := mg m5a47 midActive5_47
private theorem m5a49 : allUpTo (midModeRow 5) 49=true := mg m5a48 midActive5_48
private theorem m5a50 : allUpTo (midModeRow 5) 50=true := mg m5a49 midActive5_49
private theorem m5a51 : allUpTo (midModeRow 5) 51=true := mg m5a50 midActive5_50
private theorem m5a52 : allUpTo (midModeRow 5) 52=true := mg m5a51 midActive5_51
private theorem m5a53 : allUpTo (midModeRow 5) 53=true := mg m5a52 midActive5_52
private theorem m5a54 : allUpTo (midModeRow 5) 54=true := mg m5a53 midActive5_53
private theorem m5a55 : allUpTo (midModeRow 5) 55=true := mg m5a54 midActive5_54
private theorem m5a56 : allUpTo (midModeRow 5) 56=true := mg m5a55 midActive5_55
private theorem m5a57 : allUpTo (midModeRow 5) 57=true := mg m5a56 midActive5_56
private theorem m5a58 : allUpTo (midModeRow 5) 58=true := mg m5a57 midActive5_57
private theorem m5a59 : allUpTo (midModeRow 5) 59=true := mg m5a58 midActive5_58
private theorem m5a60 : allUpTo (midModeRow 5) 60=true := mg m5a59 midActive5_59
private theorem m5a61 : allUpTo (midModeRow 5) 61=true := mg m5a60 midActive5_60
private theorem m5a62 : allUpTo (midModeRow 5) 62=true := mg m5a61 midActive5_61
private theorem m5a63 : allUpTo (midModeRow 5) 63=true := mg m5a62 midActive5_62
private theorem m5a64 : allUpTo (midModeRow 5) 64=true := mg m5a63 midActive5_63
private theorem m5a65 : allUpTo (midModeRow 5) 65=true := mg m5a64 midActive5_64
private theorem m5a66 : allUpTo (midModeRow 5) 66=true := mg m5a65 midActive5_65
private theorem m6a0 : allUpTo (midModeRow 6) 0=true := rfl
private theorem m6a1 : allUpTo (midModeRow 6) 1=true := mg m6a0 midActive6_00
private theorem m6a2 : allUpTo (midModeRow 6) 2=true := mg m6a1 midActive6_01
private theorem m6a3 : allUpTo (midModeRow 6) 3=true := mg m6a2 midActive6_02
private theorem m6a4 : allUpTo (midModeRow 6) 4=true := mg m6a3 midActive6_03
private theorem m6a5 : allUpTo (midModeRow 6) 5=true := mg m6a4 midActive6_04
private theorem m6a6 : allUpTo (midModeRow 6) 6=true := mg m6a5 midActive6_05
private theorem m6a7 : allUpTo (midModeRow 6) 7=true := mg m6a6 midActive6_06
private theorem m6a8 : allUpTo (midModeRow 6) 8=true := mg m6a7 midActive6_07
private theorem m6a9 : allUpTo (midModeRow 6) 9=true := mg m6a8 midActive6_08
private theorem m6a10 : allUpTo (midModeRow 6) 10=true := mg m6a9 midActive6_09
private theorem m6a11 : allUpTo (midModeRow 6) 11=true := mg m6a10 midActive6_10
private theorem m6a12 : allUpTo (midModeRow 6) 12=true := mg m6a11 midActive6_11
private theorem m6a13 : allUpTo (midModeRow 6) 13=true := mg m6a12 midActive6_12
private theorem m6a14 : allUpTo (midModeRow 6) 14=true := mg m6a13 midActive6_13
private theorem m6a15 : allUpTo (midModeRow 6) 15=true := mg m6a14 midActive6_14
private theorem m6a16 : allUpTo (midModeRow 6) 16=true := mg m6a15 midActive6_15
private theorem m6a17 : allUpTo (midModeRow 6) 17=true := mg m6a16 midActive6_16
private theorem m6a18 : allUpTo (midModeRow 6) 18=true := mg m6a17 midActive6_17
private theorem m6a19 : allUpTo (midModeRow 6) 19=true := mg m6a18 midActive6_18
private theorem m6a20 : allUpTo (midModeRow 6) 20=true := mg m6a19 midActive6_19
private theorem m6a21 : allUpTo (midModeRow 6) 21=true := mg m6a20 midActive6_20
private theorem m6a22 : allUpTo (midModeRow 6) 22=true := mg m6a21 midActive6_21
private theorem m6a23 : allUpTo (midModeRow 6) 23=true := mg m6a22 midActive6_22
private theorem m6a24 : allUpTo (midModeRow 6) 24=true := mg m6a23 midActive6_23
private theorem m6a25 : allUpTo (midModeRow 6) 25=true := mg m6a24 midActive6_24
private theorem m6a26 : allUpTo (midModeRow 6) 26=true := mg m6a25 midActive6_25
private theorem m6a27 : allUpTo (midModeRow 6) 27=true := mg m6a26 midActive6_26
private theorem m6a28 : allUpTo (midModeRow 6) 28=true := mg m6a27 midActive6_27
private theorem m6a29 : allUpTo (midModeRow 6) 29=true := mg m6a28 midActive6_28
private theorem m6a30 : allUpTo (midModeRow 6) 30=true := mg m6a29 midActive6_29
private theorem m6a31 : allUpTo (midModeRow 6) 31=true := mg m6a30 midActive6_30
private theorem m6a32 : allUpTo (midModeRow 6) 32=true := mg m6a31 midActive6_31
private theorem m6a33 : allUpTo (midModeRow 6) 33=true := mg m6a32 midActive6_32
private theorem m6a34 : allUpTo (midModeRow 6) 34=true := mg m6a33 midActive6_33
private theorem m6a35 : allUpTo (midModeRow 6) 35=true := mg m6a34 midActive6_34
private theorem m6a36 : allUpTo (midModeRow 6) 36=true := mg m6a35 midActive6_35
private theorem m6a37 : allUpTo (midModeRow 6) 37=true := mg m6a36 midActive6_36
private theorem m6a38 : allUpTo (midModeRow 6) 38=true := mg m6a37 midActive6_37
private theorem m6a39 : allUpTo (midModeRow 6) 39=true := mg m6a38 midActive6_38
private theorem m6a40 : allUpTo (midModeRow 6) 40=true := mg m6a39 midActive6_39
private theorem m6a41 : allUpTo (midModeRow 6) 41=true := mg m6a40 midActive6_40
private theorem m6a42 : allUpTo (midModeRow 6) 42=true := mg m6a41 midActive6_41
private theorem m6a43 : allUpTo (midModeRow 6) 43=true := mg m6a42 midActive6_42
private theorem m6a44 : allUpTo (midModeRow 6) 44=true := mg m6a43 midActive6_43
private theorem m6a45 : allUpTo (midModeRow 6) 45=true := mg m6a44 midActive6_44
private theorem m6a46 : allUpTo (midModeRow 6) 46=true := mg m6a45 midActive6_45
private theorem m6a47 : allUpTo (midModeRow 6) 47=true := mg m6a46 midActive6_46
private theorem m6a48 : allUpTo (midModeRow 6) 48=true := mg m6a47 midActive6_47
private theorem m6a49 : allUpTo (midModeRow 6) 49=true := mg m6a48 midActive6_48
private theorem m6a50 : allUpTo (midModeRow 6) 50=true := mg m6a49 midActive6_49
private theorem m6a51 : allUpTo (midModeRow 6) 51=true := mg m6a50 midActive6_50
private theorem m6a52 : allUpTo (midModeRow 6) 52=true := mg m6a51 midActive6_51
private theorem m6a53 : allUpTo (midModeRow 6) 53=true := mg m6a52 midActive6_52
private theorem m6a54 : allUpTo (midModeRow 6) 54=true := mg m6a53 midActive6_53
private theorem m6a55 : allUpTo (midModeRow 6) 55=true := mg m6a54 midActive6_54
private theorem m6a56 : allUpTo (midModeRow 6) 56=true := mg m6a55 midActive6_55
private theorem m6a57 : allUpTo (midModeRow 6) 57=true := mg m6a56 midActive6_56
private theorem m6a58 : allUpTo (midModeRow 6) 58=true := mg m6a57 midActive6_57
private theorem m6a59 : allUpTo (midModeRow 6) 59=true := mg m6a58 midActive6_58
private theorem m6a60 : allUpTo (midModeRow 6) 60=true := mg m6a59 midActive6_59
private theorem m6a61 : allUpTo (midModeRow 6) 61=true := mg m6a60 midActive6_60
private theorem m6a62 : allUpTo (midModeRow 6) 62=true := mg m6a61 midActive6_61
private theorem m6a63 : allUpTo (midModeRow 6) 63=true := mg m6a62 midActive6_62
private theorem m6a64 : allUpTo (midModeRow 6) 64=true := mg m6a63 midActive6_63
private theorem m6a65 : allUpTo (midModeRow 6) 65=true := mg m6a64 midActive6_64
private theorem m6a66 : allUpTo (midModeRow 6) 66=true := mg m6a65 midActive6_65
theorem base_row_checked (i : Fin 66) : midBaseRow i=true := (allUpTo_spec _ _).mp basea66 i i.isLt
theorem active_row_checked (k : Fin 7) (i : Fin 66) : midModeRow k i=true := by
  match k with
  | ⟨0,_⟩ => exact (allUpTo_spec _ _).mp m0a66 i i.isLt
  | ⟨1,_⟩ => exact (allUpTo_spec _ _).mp m1a66 i i.isLt
  | ⟨2,_⟩ => exact (allUpTo_spec _ _).mp m2a66 i i.isLt
  | ⟨3,_⟩ => exact (allUpTo_spec _ _).mp m3a66 i i.isLt
  | ⟨4,_⟩ => exact (allUpTo_spec _ _).mp m4a66 i i.isLt
  | ⟨5,_⟩ => exact (allUpTo_spec _ _).mp m5a66 i i.isLt
  | ⟨6,_⟩ => exact (allUpTo_spec _ _).mp m6a66 i i.isLt
  | ⟨n+7,h⟩ => omega
end BidiscBohr.SchurCert

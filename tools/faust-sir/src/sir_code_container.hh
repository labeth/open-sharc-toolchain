// ENGMODEL-OWNER-UNIT: FU-TC-FAUST-SIR
/************************************************************************
    FAUST compiler: SIR backend (sharc-cc's typed SSA IR, open-sharc-toolchain)
    Copyright (C) 2026 the open-sharc-toolchain authors
    ---------------------------------------------------------------------
    This program is free software; you can redistribute it and/or modify
    it under the terms of the GNU General Public License as published by
    the Free Software Foundation; either version 3 of the License, or
    (at your option) any later version.

    This program is distributed in the hope that it will be useful,
    but WITHOUT ANY WARRANTY; without even the implied warranty of
    MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
    GNU General Public License for more details.
 ************************************************************************/
// SPDX-License-Identifier: GPL-3.0-or-later

#ifndef _SIR_CODE_CONTAINER_H
#define _SIR_CODE_CONTAINER_H

#include "code_container.hh"
#include "dsp_factory.hh"
#include "sir_instructions.hh"

// `-lang sir`: the DSP class as a sharc-cc SIR module (tools/faust-sir/README.md).
//
// The module has the functions of Faust's C output (`-lang c -single`), with the same names
// and C calling convention, so a C harness written for the C output links with it:
// metadataNAME, getSampleRateNAME, getNumInputsNAME, getNumOutputsNAME, classInitNAME,
// instanceResetUserInterfaceNAME, instanceClearNAME, instanceConstantsNAME, instanceInitNAME,
// initNAME, buildUserInterfaceNAME and computeNAME. The DSP struct layout is the module's
// own: the header comment gives its size (`; faust-sir class NAME words N inputs I outputs O`).
class SirCodeContainer : public virtual CodeContainer {
   protected:
    std::ostream*     fOut;
    static SirModule* gModule;

    void layout();
    void collectFunTypes(BlockInst* block);
    void globals(BlockInst* block, SirInstVisitor* producer, const std::set<std::string>& written);

   public:
    SirCodeContainer(const std::string& name, int numInputs, int numOutputs, std::ostream* out,
                     int sub_container_type);
    // TRLC-LINKS: REQ-TC-478
    virtual ~SirCodeContainer() {}

    virtual void produceClass();
    virtual void produceInternal();
    // TRLC-LINKS: REQ-TC-478
    virtual void printHeader() {}
    virtual dsp_factory_base* produceFactory();

    CodeContainer* createScalarContainer(const std::string& name, int sub_container_type);

    static CodeContainer* createContainer(const std::string& name, int numInputs,
                                          int numOutputs, std::ostream* dst);
};

#endif
